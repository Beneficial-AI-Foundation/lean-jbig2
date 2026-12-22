#!/usr/bin/env python3
"""Extract the JBIG2 images of PDF files (Plan.md section 8.4; docs/corpus.md, group pdf_jbig2).

Run from anywhere as:   python3 -I scripts/extract-pdf-jbig2.py [options] [PDF ...]

For every image XObject whose /Filter chain contains /JBIG2Decode, the filters before
/JBIG2Decode are applied (FlateDecode without predictor, LZWDecode, ASCIIHexDecode,
ASCII85Decode, RunLengthDecode; anything else, or a filter after /JBIG2Decode, skips the
image with a reason) and the result is written as the embedded stream; the stream named by
/JBIG2Globals in the matching /DecodeParms (all its filters applied) is written once per
globals object.  Per PDF, in OUT/<pdf stem>/:

  obj<N>.jb2e      the embedded JBIG2 stream of image object N (ISO 32000-1 7.4.7)
  obj<G>.globals   the /JBIG2Globals stream object G (shared by every image naming it)
  obj<N>.json      sidecar: object, /Width, /Height, /BitsPerComponent, /ImageMask,
                   /Decode, /ColorSpace, filter chain, files with size and SHA-256
  index.json       every image of the PDF, plus the JBIG2 images skipped and why

The PDF is read with `qpdf --json=2 --json-stream-data=inline --decode-level=none` when qpdf
is on PATH (it handles xref streams, object streams, broken xref tables and encryption);
otherwise, or with --no-qpdf, with a small pure-Python parser that scans for `N G obj`,
reads streams by /Length and expands object streams.  It does not decrypt: an encrypted PDF
needs qpdf.  Both readers yield the same bytes on the corpus (checked when it was built).

Modes:
  PDF ... [--out DIR]   extract the given PDFs (default OUT: ./pdf-jbig2-out).
  --list                print what would be extracted; write nothing.
  --manifest            extract every manifest file with role `pdf-source` (all groups, or
                        --group/--only) into corpus/files/<its jbig2_extract.dir> and verify
                        the results against the manifest (size, SHA-256, dimensions).
  --manifest --check    verify the extracted files only: no extraction, no writes.
                        Without qpdf, an encrypted PDF (entry with `pdf_password`) is
                        skipped by --manifest and reported (SKIP), not failed.
  --root DIR            files directory for --manifest (default corpus/files).
  --no-qpdf             use the pure-Python reader even when qpdf is present.
  --password PW         password of an encrypted PDF (needs qpdf); in --manifest mode a
                        file entry's `pdf_password` is used.

Exit status 1 on any failure.  Standard library only (plus the qpdf executable when present).
The PDFs are untrusted input: they are parsed as data, never executed; output names are
derived from object numbers only.
"""
import argparse
import base64
import binascii
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import zlib

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
MANIFEST = os.path.join(REPO, "corpus", "manifest.json")
DEFAULT_ROOT = os.path.join(REPO, "corpus", "files")

FILTER_ALIASES = {"AHx": "ASCIIHexDecode", "A85": "ASCII85Decode", "LZW": "LZWDecode",
                  "Fl": "FlateDecode", "RL": "RunLengthDecode", "CCF": "CCITTFaxDecode",
                  "DCT": "DCTDecode"}


class Name(str):
    """A PDF name (without the slash)."""


class Ref(tuple):
    """An indirect reference (num, gen)."""


class Skip(Exception):
    """An image that cannot be extracted; the message says why."""


class PdfError(Exception):
    """A PDF that cannot be read at all."""


def sha256(data):
    return hashlib.sha256(data).hexdigest()


# ---------------------------------------------------------------------------------------
# Filters (only those that may precede /JBIG2Decode in practice)

def ascii_hex(data):
    s = re.sub(rb"\s+", b"", data)
    end = s.find(b">")
    if end >= 0:
        s = s[:end]
    if len(s) % 2:
        s += b"0"
    try:
        return binascii.unhexlify(s)
    except binascii.Error as e:
        raise Skip("ASCIIHexDecode: %s" % e)


def ascii85(data):
    s = re.sub(rb"\s+", b"", data)
    if s.startswith(b"<~"):
        s = s[2:]
    end = s.find(b"~>")
    if end >= 0:
        s = s[:end]
    out = bytearray()
    group = []
    for c in s:
        if c == ord("z") and not group:
            out += b"\0\0\0\0"
            continue
        if not 33 <= c <= 117:
            raise Skip("ASCII85Decode: bad byte %d" % c)
        group.append(c - 33)
        if len(group) == 5:
            v = 0
            for d in group:
                v = v * 85 + d
            if v > 0xFFFFFFFF:
                raise Skip("ASCII85Decode: group overflow")
            out += v.to_bytes(4, "big")
            group = []
    if group:
        n = len(group)
        if n == 1:
            raise Skip("ASCII85Decode: lone final byte")
        group += [84] * (5 - n)
        v = 0
        for d in group:
            v = v * 85 + d
        out += (v & 0xFFFFFFFF).to_bytes(4, "big")[: n - 1]
    return bytes(out)


def run_length(data):
    out = bytearray()
    i = 0
    while i < len(data):
        n = data[i]
        i += 1
        if n == 128:
            break
        if n < 128:
            out += data[i:i + n + 1]
            i += n + 1
        else:
            if i < len(data):
                out += bytes([data[i]]) * (257 - n)
            i += 1
    return bytes(out)


def lzw(data, early=1):
    out = bytearray()
    table = [bytes([i]) for i in range(256)] + [None, None]
    width, prev, bitbuf, nbits = 9, None, 0, 0
    for byte in data:
        bitbuf = (bitbuf << 8) | byte
        nbits += 8
        while nbits >= width:
            nbits -= width
            code = (bitbuf >> nbits) & ((1 << width) - 1)
            if code == 256:
                table = table[:258]
                width, prev = 9, None
                continue
            if code == 257:
                return bytes(out)
            if code < len(table) and table[code] is not None:
                entry = table[code]
                if prev is not None:
                    table.append(prev + entry[:1])
            elif prev is not None and code == len(table):
                entry = prev + prev[:1]
                table.append(entry)
            else:
                raise Skip("LZWDecode: bad code %d" % code)
            out += entry
            prev = entry
            if len(table) + early >= (1 << width) and width < 12:
                width += 1
    return bytes(out)


def flate(data):
    d = zlib.decompressobj()
    try:
        out = d.decompress(data)
        out += d.flush()
    except zlib.error as e:
        raise Skip("FlateDecode: %s" % e)
    return out


def apply_filter(name, parms, data):
    name = FILTER_ALIASES.get(name, name)
    parms = parms if isinstance(parms, dict) else {}
    if name in ("FlateDecode", "LZWDecode"):
        pred = parms.get("Predictor", 1)
        if pred not in (1, None):
            raise Skip("%s with /Predictor %s is not supported" % (name, pred))
        if name == "FlateDecode":
            return flate(data)
        return lzw(data, parms.get("EarlyChange", 1))
    if name == "ASCIIHexDecode":
        return ascii_hex(data)
    if name == "ASCII85Decode":
        return ascii85(data)
    if name == "RunLengthDecode":
        return run_length(data)
    raise Skip("filter /%s before /JBIG2Decode is not supported" % name)


def as_list(x):
    if x is None:
        return []
    return list(x) if isinstance(x, list) else [x]


# ---------------------------------------------------------------------------------------
# Reader 1: qpdf --json=2

def qpdf_version(exe):
    try:
        r = subprocess.run([exe, "--version"], capture_output=True, text=True, timeout=30)
        return r.stdout.splitlines()[0].strip() if r.stdout else "qpdf"
    except (OSError, subprocess.SubprocessError):
        return "qpdf"


REF_RE = re.compile(r"^(\d+) (\d+) R$")


def from_qpdf_json(v):
    if isinstance(v, dict):
        return {k[1:] if k.startswith("/") else k: from_qpdf_json(x) for k, x in v.items()}
    if isinstance(v, list):
        return [from_qpdf_json(x) for x in v]
    if isinstance(v, str):
        if v.startswith("/"):
            return Name(v[1:])
        m = REF_RE.match(v)
        if m:
            return Ref((int(m.group(1)), int(m.group(2))))
        if v.startswith("u:"):
            return v[2:].encode("utf-8")
        if v.startswith("b:"):
            return binascii.unhexlify(v[2:])
        return v.encode("utf-8")
    return v


def read_with_qpdf(path, exe, password=None):
    """Returns ({(num, gen): value}, {(num, gen): (dict, raw data)})."""
    cmd = [exe, "--json=2", "--json-key=qpdf", "--json-stream-data=inline", "--decode-level=none"]
    if password is not None:
        cmd.append("--password=" + password)
    cmd += [path, "-"]
    r = subprocess.run(cmd, capture_output=True, timeout=600)
    if r.returncode not in (0, 3):  # 3 = success with warnings
        raise PdfError("qpdf exit %d: %s" % (r.returncode, r.stderr.decode("utf-8", "replace").strip()[:300]))
    doc = json.loads(r.stdout)
    objects, streams = {}, {}
    for key, obj in doc["qpdf"][1].items():
        m = re.match(r"^obj:(\d+) (\d+) R$", key)
        if not m:
            continue
        ref = (int(m.group(1)), int(m.group(2)))
        if "stream" in obj:
            s = obj["stream"]
            data = base64.b64decode(s.get("data", "")) if s.get("data") is not None else b""
            streams[ref] = (from_qpdf_json(s.get("dict", {})), data)
            objects[ref] = streams[ref][0]
        else:
            objects[ref] = from_qpdf_json(obj.get("value"))
    return objects, streams


# ---------------------------------------------------------------------------------------
# Reader 2: pure Python (unencrypted PDFs; scans for objects, no xref needed)

WS = b"\x00\t\n\x0c\r "
DELIM = b"()<>[]{}/%"


class Lexer:
    def __init__(self, data, pos=0):
        self.d, self.p = data, pos

    def skip_ws(self):
        d = self.d
        while self.p < len(d):
            c = d[self.p]
            if c in WS:
                self.p += 1
            elif c == 0x25:  # % comment
                while self.p < len(d) and d[self.p] not in b"\r\n":
                    self.p += 1
            else:
                break

    def token(self):
        self.skip_ws()
        d, p = self.d, self.p
        if p >= len(d):
            return None
        c = d[p]
        if c in b"[]{}":
            self.p += 1
            return bytes([c])
        if c == 0x3C:  # <
            if d[p:p + 2] == b"<<":
                self.p += 2
                return b"<<"
            end = d.find(b">", p)
            if end < 0:
                raise PdfError("unterminated hex string")
            self.p = end + 1
            s = re.sub(rb"\s+", b"", d[p + 1:end])
            if len(s) % 2:
                s += b"0"
            return ("str", binascii.unhexlify(s))
        if c == 0x3E:
            if d[p:p + 2] == b">>":
                self.p += 2
                return b">>"
            raise PdfError("stray >")
        if c == 0x28:  # (
            return ("str", self.literal())
        if c == 0x2F:  # /
            q = p + 1
            while q < len(d) and d[q] not in WS and d[q] not in DELIM:
                q += 1
            self.p = q
            raw = d[p + 1:q]
            name = re.sub(rb"#([0-9A-Fa-f]{2})", lambda m: bytes([int(m.group(1), 16)]), raw)
            return Name(name.decode("latin-1"))
        q = p
        while q < len(d) and d[q] not in WS and d[q] not in DELIM:
            q += 1
        if q == p:
            self.p += 1
            return bytes([c])
        self.p = q
        return d[p:q]

    def literal(self):
        d, p = self.d, self.p + 1
        out, depth = bytearray(), 1
        esc = {ord("n"): b"\n", ord("r"): b"\r", ord("t"): b"\t", ord("b"): b"\b", ord("f"): b"\f"}
        while p < len(d):
            c = d[p]
            if c == 0x5C:  # backslash
                p += 1
                if p >= len(d):
                    break
                e = d[p]
                if e in esc:
                    out += esc[e]
                    p += 1
                elif 0x30 <= e <= 0x37:
                    m = re.match(rb"[0-7]{1,3}", d[p:p + 3])
                    out.append(int(m.group(0), 8) & 0xFF)
                    p += len(m.group(0))
                elif e == 0x0D:
                    p += 2 if d[p + 1:p + 2] == b"\n" else 1
                elif e == 0x0A:
                    p += 1
                else:
                    out.append(e)
                    p += 1
                continue
            if c == 0x28:
                depth += 1
            elif c == 0x29:
                depth -= 1
                if depth == 0:
                    self.p = p + 1
                    return bytes(out)
            out.append(c)
            p += 1
        raise PdfError("unterminated literal string")

    def value(self, depth=0):
        if depth > 100:
            raise PdfError("nesting too deep")
        t = self.token()
        if t is None:
            raise PdfError("unexpected end of data")
        if isinstance(t, Name):
            return t
        if isinstance(t, tuple):
            return t[1]
        if t == b"<<":
            out = {}
            while True:
                save = self.p
                k = self.token()
                if k == b">>":
                    return out
                if not isinstance(k, Name):
                    raise PdfError("dictionary key is not a name at %d" % save)
                out[str(k)] = self.value(depth + 1)
        if t == b"[":
            out = []
            while True:
                save = self.p
                if self.token() == b"]":
                    return out
                self.p = save
                out.append(self.value(depth + 1))
        if t == b"true":
            return True
        if t == b"false":
            return False
        if t == b"null":
            return None
        if re.fullmatch(rb"[+-]?\d+", t):
            n = int(t)
            save = self.p
            t2 = self.token()
            if isinstance(t2, bytes) and re.fullmatch(rb"\d+", t2):
                t3 = self.token()
                if t3 == b"R":
                    return Ref((n, int(t2)))
            self.p = save
            return n
        if re.fullmatch(rb"[+-]?(\d+\.\d*|\.\d+|\d+\.)", t):
            return float(t)
        raise PdfError("unexpected token %r" % t[:20])


OBJ_RE = re.compile(rb"(?<![0-9])(\d{1,10})\s+(\d{1,5})\s+obj\b")


def read_python(path):
    with open(path, "rb") as f:
        data = f.read()
    if re.search(rb"/Encrypt\s*\d+\s+\d+\s+R", data) or re.search(rb"/Encrypt\s*<<", data):
        raise PdfError("encrypted PDF: the pure-Python reader does not decrypt (install qpdf)")
    raw = {}  # ref -> (value, stream_start or None)
    for m in OBJ_RE.finditer(data):
        ref = (int(m.group(1)), int(m.group(2)))
        lx = Lexer(data, m.end())
        try:
            v = lx.value()
        except (PdfError, ValueError, binascii.Error):
            continue
        start = None
        lx.skip_ws()
        if isinstance(v, dict) and data.startswith(b"stream", lx.p):
            start = lx.p + 6
            if data[start:start + 2] == b"\r\n":
                start += 2
            elif data[start:start + 1] in (b"\n", b"\r"):
                start += 1
        raw[ref] = (v, start)  # later definitions (incremental updates) win
    objects, streams = {}, {}

    def resolve_len(v):
        if isinstance(v, Ref):
            o = raw.get(tuple(v))
            return o[0] if o and isinstance(o[0], int) else None
        return v if isinstance(v, int) else None

    for ref, (v, start) in raw.items():
        objects[ref] = v
        if start is None:
            continue
        n = resolve_len(v.get("Length"))
        end = start + n if n is not None and n >= 0 else -1
        if n is None or end > len(data) or not re.match(rb"\s*endstream", data[end:end + 40]):
            e = data.find(b"endstream", start)  # bad /Length: fall back to the keyword
            if e < 0:
                continue
            end = e  # like qpdf's recovery: keep everything up to the keyword, EOL included
        streams[ref] = (v, data[start:end])
    # object streams: fill in objects not defined directly
    for ref, (d, body) in list(streams.items()):
        if d.get("Type") != "ObjStm":
            continue
        try:
            content = body
            for fname, parms in zip(as_list(d.get("Filter")), as_list(d.get("DecodeParms")) + [None] * 8):
                content = apply_filter(str(fname), parms, content)
            n, first = int(d["N"]), int(d["First"])
            lx = Lexer(content)
            pairs = [(int(lx.token()), int(lx.token())) for _ in range(n)]
            for num, off in pairs:
                if (num, 0) in objects:
                    continue
                objects[(num, 0)] = Lexer(content, first + off).value()
        except (Skip, PdfError, KeyError, ValueError, TypeError):
            continue
    return objects, streams


# ---------------------------------------------------------------------------------------
# Extraction

def jsonable(v, objects, depth=0):
    """A JSON form of a PDF value: names as '/Name', references resolved (to depth 3)."""
    if isinstance(v, Ref):
        if depth >= 3 or tuple(v) not in objects:
            return "%d %d R" % v
        return jsonable(objects[tuple(v)], objects, depth + 1)
    if isinstance(v, Name):
        return "/" + v
    if isinstance(v, dict):
        return {"/" + k: jsonable(x, objects, depth + 1) for k, x in v.items()}
    if isinstance(v, list):
        return [jsonable(x, objects, depth + 1) for x in v]
    if isinstance(v, bytes):
        return v.decode("latin-1")
    return v


def deref(v, objects):
    seen = 0
    while isinstance(v, Ref) and seen < 32:
        v = objects.get(tuple(v))
        seen += 1
    return v


def extract_pdf(path, use_qpdf=True, password=None):
    """Returns (index dict, {filename: bytes}).  password: for an encrypted PDF (qpdf only)."""
    with open(path, "rb") as f:
        pdf_bytes = f.read()
    exe = shutil.which("qpdf") if use_qpdf else None
    if exe:
        objects, streams = read_with_qpdf(path, exe, password)
        reader = qpdf_version(exe)
    else:
        objects, streams = read_python(path)
        reader = "python"
    files, images, skipped = {}, [], []
    for ref in sorted(streams):
        d, raw = streams[ref]
        if d.get("Subtype") != "Image":
            continue
        filters = [str(FILTER_ALIASES.get(str(f), str(f))) for f in as_list(deref(d.get("Filter"), objects))]
        if "JBIG2Decode" not in filters:
            continue
        parms = [deref(p, objects) for p in as_list(deref(d.get("DecodeParms"), objects))]
        parms += [None] * (len(filters) - len(parms))
        k = filters.index("JBIG2Decode")
        try:
            if k != len(filters) - 1:
                raise Skip("filters after /JBIG2Decode: %s" % filters[k + 1:])
            data = raw
            for fname, p in zip(filters[:k], parms[:k]):
                data = apply_filter(fname, p, data)
            g = parms[k].get("JBIG2Globals") if isinstance(parms[k], dict) else None
            gentry = None
            if g is not None:
                if not isinstance(g, Ref) or tuple(g) not in streams:
                    raise Skip("/JBIG2Globals is not a stream reference: %r" % (g,))
                gd, graw = streams[tuple(g)]
                gdata = graw
                gf = [str(FILTER_ALIASES.get(str(f), str(f))) for f in as_list(deref(gd.get("Filter"), objects))]
                gp = [deref(p, objects) for p in as_list(deref(gd.get("DecodeParms"), objects))]
                gp += [None] * (len(gf) - len(gp))
                for fname, p in zip(gf, gp):
                    gdata = apply_filter(fname, p, gdata)
                gname = "obj%d.globals" % g[0]
                files[gname] = gdata
                gentry = {"file": gname, "object": g[0], "generation": g[1], "filters": gf,
                          "size": len(gdata), "sha256": sha256(gdata)}
        except Skip as e:
            skipped.append({"object": ref[0], "generation": ref[1], "reason": str(e)})
            continue
        name = "obj%d" % ref[0]
        files[name + ".jb2e"] = data
        img = {
            "object": ref[0], "generation": ref[1],
            "width": deref(d.get("Width"), objects), "height": deref(d.get("Height"), objects),
            "bits_per_component": deref(d.get("BitsPerComponent"), objects),
            "image_mask": bool(deref(d.get("ImageMask"), objects) or False),
            "decode": jsonable(d.get("Decode"), objects),
            "colorspace": jsonable(d.get("ColorSpace"), objects),
            "filters": filters, "applied_filters": filters[:k],
            "stream": {"file": name + ".jb2e", "size": len(data), "sha256": sha256(data)},
            "globals": gentry,
        }
        images.append(img)
    index = {"pdf": os.path.basename(path), "pdf_size": len(pdf_bytes), "pdf_sha256": sha256(pdf_bytes),
             "reader": reader, "images": images, "skipped": skipped}
    return index, files


def write_out(outdir, index, files):
    os.makedirs(outdir, exist_ok=True)
    for name, data in files.items():
        tmp = os.path.join(outdir, name + ".part")
        with open(tmp, "wb") as f:
            f.write(data)
        os.replace(tmp, os.path.join(outdir, name))
    for img in index["images"]:
        side = dict(img, pdf=index["pdf"], pdf_sha256=index["pdf_sha256"], reader=index["reader"])
        with open(os.path.join(outdir, "obj%d.json" % img["object"]), "w", encoding="utf-8") as f:
            json.dump(side, f, indent=1, sort_keys=True)
            f.write("\n")
    with open(os.path.join(outdir, "index.json"), "w", encoding="utf-8") as f:
        json.dump(index, f, indent=1, sort_keys=True)
        f.write("\n")


def summary(index):
    g = len({i["globals"]["object"] for i in index["images"] if i["globals"]})
    return "%d JBIG2 images, %d globals streams, %d skipped" % (len(index["images"]), g, len(index["skipped"]))


# ---------------------------------------------------------------------------------------
# Manifest mode

def file_ok(path, size, digest):
    if not os.path.isfile(path):
        return "missing"
    if os.path.getsize(path) != size:
        return "size %d, expected %d" % (os.path.getsize(path), size)
    with open(path, "rb") as f:
        actual = sha256(f.read())
    return None if actual == digest else "sha256 %s, expected %s" % (actual, digest)


def local(root, rel):
    parts = rel.split("/")
    if rel.startswith("/") or "\\" in rel or any(p in ("", ".", "..") for p in parts):
        raise ValueError("unsafe path in manifest: %r" % rel)
    return os.path.join(root, *parts)


def manifest_mode(args):
    with open(MANIFEST, encoding="utf-8") as f:
        manifest = json.load(f)
    root = os.path.abspath(args.root) if args.root else DEFAULT_ROOT
    failures, n_pdf, n_img, n_glob, n_skip, checked = [], 0, 0, 0, 0, set()
    have_qpdf = shutil.which("qpdf") is not None and not args.no_qpdf
    for gname, g in manifest["groups"].items():
        if args.group and gname not in args.group:
            continue
        for e in g.get("files", []):
            if "pdf-source" not in e.get("roles", []) or "jbig2_extract" not in e:
                continue
            if args.only and not any(t in e["path"] for t in args.only):
                continue
            spec = e["jbig2_extract"]
            outdir = local(root, spec["dir"])
            if not args.check and e.get("pdf_password") and not have_qpdf:
                print("SKIP %s: encrypted, needs qpdf (its extracted files are not verified)" % e["path"])
                n_skip += 1
                continue
            n_pdf += 1
            if not args.check:
                bad = file_ok(local(root, e["path"]), e["size"], e["sha256"])
                if bad:
                    failures.append((e["path"], "source PDF %s (run scripts/fetch-corpus.py first)" % bad))
                    continue
                try:
                    index, files = extract_pdf(local(root, e["path"]), not args.no_qpdf, e.get("pdf_password"))
                except (PdfError, OSError, ValueError, json.JSONDecodeError, subprocess.SubprocessError) as err:
                    failures.append((e["path"], "cannot read: %s" % err))
                    continue
                write_out(outdir, index, files)
                got = {i["object"]: i for i in index["images"]}
                want = {i["object"] for i in spec["images"]}
                for obj in sorted(set(got) - want):
                    failures.append((e["path"], "image object %d extracted but not in the manifest" % obj))
                for i in spec["images"]:
                    gi = got.get(i["object"])
                    if gi is None:
                        failures.append((e["path"], "image object %d not extracted" % i["object"]))
                    elif (gi["width"], gi["height"]) != (i["width"], i["height"]):
                        failures.append((e["path"], "image object %d is %sx%s, manifest %sx%s"
                                         % (i["object"], gi["width"], gi["height"], i["width"], i["height"])))
            for i in spec["images"]:
                for part in ("stream", "globals"):
                    ent = i.get(part)
                    if not ent or ent["path"] in checked:
                        continue
                    checked.add(ent["path"])
                    bad = file_ok(local(root, ent["path"]), ent["size"], ent["sha256"])
                    if bad:
                        failures.append((ent["path"], bad))
                    elif part == "stream":
                        n_img += 1
                    else:
                        n_glob += 1
    for p, why in failures:
        print("FAIL %s: %s" % (p, why))
    print("%s: %d source PDFs; %d embedded streams and %d globals streams verified under %s; %d failed; %d skipped"
          % ("check" if args.check else "extract", n_pdf, n_img, n_glob,
             os.path.relpath(root, REPO) if root.startswith(REPO + os.sep) else root, len(failures), n_skip))
    return 1 if failures else 0


def main(argv):
    ap = argparse.ArgumentParser(description="Extract JBIG2 images (embedded streams and globals) from PDFs.")
    ap.add_argument("pdfs", nargs="*", metavar="PDF")
    ap.add_argument("--out", default="pdf-jbig2-out", help="output directory (default ./pdf-jbig2-out)")
    ap.add_argument("--list", action="store_true", help="print what would be extracted, write nothing")
    ap.add_argument("--no-qpdf", action="store_true", help="use the pure-Python reader")
    ap.add_argument("--password", help="password of an encrypted PDF (qpdf only)")
    ap.add_argument("--manifest", action="store_true", help="extract and verify the manifest's pdf-source files")
    ap.add_argument("--check", action="store_true", help="with --manifest: verify only, no writes")
    ap.add_argument("--root", metavar="DIR", help="with --manifest: files directory (default corpus/files)")
    ap.add_argument("--group", action="append", metavar="NAME", help="with --manifest: select a group")
    ap.add_argument("--only", action="append", metavar="TEXT", help="with --manifest: paths containing TEXT")
    args = ap.parse_args(argv)
    if args.manifest:
        if args.pdfs:
            ap.error("--manifest takes no PDF arguments")
        return manifest_mode(args)
    if args.check:
        ap.error("--check needs --manifest")
    if not args.pdfs:
        ap.error("no PDF given")
    status = 0
    for path in args.pdfs:
        try:
            index, files = extract_pdf(path, not args.no_qpdf, args.password)
        except (PdfError, OSError, ValueError, json.JSONDecodeError, subprocess.SubprocessError) as err:
            print("FAIL %s: %s" % (path, err))
            status = 1
            continue
        stem = os.path.splitext(os.path.basename(path))[0]
        print("%s: %s (%s)" % (path, summary(index), index["reader"]))
        for i in index["images"]:
            gl = (" globals obj%d (%d bytes)" % (i["globals"]["object"], i["globals"]["size"])) if i["globals"] else ""
            print("  obj%-6d %5sx%-5s bpc=%s mask=%s decode=%s filters=%s %d bytes%s"
                  % (i["object"], i["width"], i["height"], i["bits_per_component"], i["image_mask"],
                     i["decode"], "/".join(i["filters"]), i["stream"]["size"], gl))
        for s in index["skipped"]:
            print("  SKIP obj%d: %s" % (s["object"], s["reason"]))
        if not args.list:
            write_out(os.path.join(args.out, stem), index, files)
    return status


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
