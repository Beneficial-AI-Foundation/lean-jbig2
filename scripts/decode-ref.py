#!/usr/bin/env python3
"""Reference decoders (oracles) for JBIG2 streams (Plan.md sections 8.3, 10; task 0.7).

Run with the standard library only:

    python3 -I scripts/decode-ref.py FILE.jb2                 # annex-D file (sequential or random access)
    python3 -I scripts/decode-ref.py -e STREAM [--globals G]  # PDF-embedded stream (+ /JBIG2Globals)
    python3 -I scripts/decode-ref.py --pdf FILE.pdf           # every /JBIG2Decode image of a PDF (poppler only)

  options:
    --oracle jbig2dec|poppler|hayro|all   which decoders to run (default all; repeatable)
    -o DIR / --out DIR                    write DIR/<oracle>/page-NNN.pbm (P4, 1 = black)
    --hash                                print one line per oracle: "<oracle> <sha1>"
    --json FILE                           write the JSON summary to FILE ('-' = stdout, the
                                          default when --hash is not given)
    --keep-pdf DIR                        keep the PDFs built for the poppler route in DIR

The hash is jbig2dec-compatible (what `jbig2dec --hash` prints): SHA-1 over every page in
order, each page as height rows of ceil(width/8) bytes, most significant bit first,
1 = black, no PBM header.  For jbig2dec, the hash printed by jbig2dec itself is also
recorded and checked against the one computed here from its PBM output.

Oracles (each skipped cleanly, status "skipped", when its tool is not on PATH):

  jbig2dec  Artifex jbig2dec (`-t pbm`; `-e [globals] stream` for embedded streams).  Writes
            every page of a file to one PBM, pages concatenated; split here.  Refuses files
            with the extended-template header bit; its 042_13/042_14 results are a white page
            (known_WHITE_PAGE_DECODED in test_jbig2dec.py), not a correct decode.  It exits 0
            even after a "FATAL ERROR" message; such a run is reported as failed (its pages and
            hash are still recorded).
  poppler   poppler `pdfimages` (xpdf lineage, independent of jbig2dec).  It reads only PDFs,
            so the stream is wrapped here into a minimal PDF: one image XObject per page with
            /Filter /JBIG2Decode, /DecodeParms /JBIG2Globals, width and height from the page
            information segment (an unknown height, 0xffffffff, is replaced by the largest
            end-of-stripe row + 1).  An annex-D file is first converted to embedded form:
            file header dropped, end-of-page and end-of-file segments dropped, segments with
            page association 0 become the globals, the segments of page p become image p
            (random-access files are re-interleaved header+data).  Segments of unknown data
            length (generic regions, 7.2.7) are delimited by scanning for their end marker.
            `pdfimages` (default format) writes 1-bit images as PBM with 1 = black (it
            undoes poppler's DeviceGray inversion itself; checked on annex-h.jbig2).
  hayro     hayro-jbig2 (Rust; independent lineage).  The crate has no command-line tool;
            this script calls an executable named `hayro-jbig2` (override with the
            environment variable DECODE_REF_HAYRO) with the contract
                hayro-jbig2 [--embedded] [--globals G] INPUT OUTPUT.pbm
            writing every page as concatenated P4 PBMs (1 = black), exit status 0 on
            success, and `hayro-jbig2 --version` printing its version.  Not installed in
            the sandbox (no Rust toolchain); a thin wrapper over the crate is future work.

The JSON summary records the input, its SHA-256, the mode, every tool's version, per oracle
the status (ok / failed / skipped / unsupported), its pages (width, height, SHA-1 per page),
the document hash and a diagnostic tail, and whether the oracles that succeeded agree.

Exit status: 0 = every oracle that produced pages agrees (or fewer than two did); 1 = the
oracles disagree; 2 = usage error; 3 = at least one oracle ran and none produced pages.
"""

import argparse
import hashlib
import json
import os
import re
import shutil
import struct
import subprocess
import sys
import tempfile

FILE_ID = b"\x97\x4a\x42\x32\x0d\x0a\x1a\x0a"
SEG_PAGE_INFO, SEG_END_OF_PAGE, SEG_END_OF_STRIPE, SEG_END_OF_FILE = 48, 49, 50, 51
GENERIC_REGION_TYPES = (36, 38, 39)


# --------------------------------------------------------------------------- tools

def tool_path(name):
    return shutil.which(name)


def run(cmd, timeout=600):
    try:
        r = subprocess.run(cmd, capture_output=True, timeout=timeout)
        return r.returncode, r.stdout, r.stderr
    except subprocess.TimeoutExpired:
        return -1, b"", b"timeout"
    except OSError as e:
        return -1, b"", str(e).encode()


def tail(b, n=3):
    lines = [l for l in b.decode("utf-8", "replace").splitlines() if l.strip()]
    return " | ".join(lines[-n:])


def versions():
    v = {}
    if tool_path("jbig2dec"):
        _, o, e = run(["jbig2dec", "--version"])
        v["jbig2dec"] = (o + e).decode("utf-8", "replace").strip() or "unknown"
    if tool_path("pdfimages"):
        _, o, e = run(["pdfimages", "-v"])
        v["pdfimages"] = ((o + e).decode("utf-8", "replace").strip().splitlines() or ["unknown"])[0]
    h = hayro_cmd()
    if h:
        _, o, e = run([h, "--version"])
        v["hayro-jbig2"] = (o + e).decode("utf-8", "replace").strip() or "unknown"
    v["python"] = sys.version.split()[0]
    return v


def hayro_cmd():
    c = os.environ.get("DECODE_REF_HAYRO") or "hayro-jbig2"
    return tool_path(c)


# --------------------------------------------------------------------------- PBM

def split_pbm(data):
    """Split concatenated binary PBMs (P4) into [(width, height, raster bytes)]."""
    pages, i = [], 0
    tok = re.compile(rb"(?:\s|#[^\n]*\n)*(\S+)")
    while i < len(data):
        if data[i:].strip() == b"":
            break
        if data[i:i + 2] != b"P4":
            raise ValueError("not a P4 PBM at offset %d" % i)
        j = i + 2
        nums = []
        for _ in range(2):
            m = tok.match(data, j)
            if not m:
                raise ValueError("truncated PBM header")
            nums.append(int(m.group(1)))
            j = m.end()
        j += 1  # the single whitespace after the height
        w, h = nums
        size = ((w + 7) // 8) * h
        if j + size > len(data):
            raise ValueError("truncated PBM raster")
        pages.append((w, h, data[j:j + size]))
        i = j + size
    return pages


def pbm_bytes(w, h, raster):
    return b"P4\n%d %d\n" % (w, h) + raster


def clear_padding(raster, w):
    stride = (w + 7) // 8
    pad = (8 - w % 8) % 8
    if not pad:
        return raster
    out = bytearray(raster)
    for r in range(stride - 1, len(out), stride):
        out[r] &= (0xFF << pad) & 0xFF
    return bytes(out)


def doc_hash(pages):
    h = hashlib.sha1()
    for _, _, r in pages:
        h.update(r)
    return h.hexdigest()


# --------------------------------------------------------------------------- segments (T.88 7.2, Annex D)

class Seg:
    __slots__ = ("number", "type", "page", "header", "data", "page_off", "page_size")


def parse_header(b, pos):
    """Parse one segment header at pos (7.2.2-7.2.7); return (Seg, end of header)."""
    s = Seg()
    start = pos
    s.number, = struct.unpack_from(">I", b, pos); pos += 4
    flags = b[pos]; pos += 1
    s.type = flags & 0x3F
    page4 = bool(flags & 0x40)
    c = b[pos]
    count = c >> 5
    if count == 7:
        count = struct.unpack_from(">I", b, pos)[0] & 0x1FFFFFFF
        pos += 4 + (count + 1 + 7) // 8
    elif count in (5, 6):
        raise ValueError("segment %d: invalid referred-to count %d" % (s.number, count))
    else:
        pos += 1
    rsize = 1 if s.number <= 256 else 2 if s.number <= 65536 else 4
    pos += count * rsize
    s.page_off = pos - start
    s.page_size = 4 if page4 else 1
    s.page = struct.unpack_from(">I", b, pos)[0] if page4 else b[pos]
    pos += s.page_size
    length, = struct.unpack_from(">I", b, pos); pos += 4
    if pos > len(b):
        raise ValueError("truncated segment header")
    s.header = b[start:pos]
    s.data = length  # resolved to bytes by the caller
    return s, pos


def unknown_length(b, pos, seg):
    """Data length of a generic region of unknown length (7.2.7, 7.4.6.4): scan for the end marker."""
    if seg.type not in GENERIC_REGION_TYPES:
        raise ValueError("segment %d: unknown data length on type %d" % (seg.number, seg.type))
    flags = b[pos + 17]
    mmr, template, ext = flags & 1, (flags >> 1) & 3, flags & 0x10
    marker = b"\x00\x00" if mmr else b"\xff\xac"
    # region segment information (17 bytes), flags, adaptive-template bytes (7.4.6.3: none
    # with MMR, 8 for template 0 (24 with the extended template), else 2), then the coded
    # data; the marker is followed by the 4-byte row count. The first occurrence after the
    # AT bytes is taken.
    at = 0 if mmr else (24 if ext else 8) if template == 0 else 2
    j = b.find(marker, pos + 18 + at)
    if j < 0 or j + 6 > len(b):
        raise ValueError("segment %d: end marker of unknown-length region not found" % seg.number)
    return j + 6 - pos


def parse_segments(b, pos, sequential):
    """Segments of b from pos: [Seg] with .data as bytes."""
    segs = []
    if sequential:
        while pos < len(b):
            s, pos = parse_header(b, pos)
            n = s.data if s.data != 0xFFFFFFFF else unknown_length(b, pos, s)
            s.data = b[pos:pos + n]
            if len(s.data) != n:
                raise ValueError("segment %d: truncated data" % s.number)
            pos += n
            segs.append(s)
            if s.type == SEG_END_OF_FILE:
                break
    else:
        while pos < len(b):
            s, pos = parse_header(b, pos)
            if s.data == 0xFFFFFFFF:
                raise ValueError("unknown data length in a random-access file")
            segs.append(s)
            if s.type == SEG_END_OF_FILE:
                break
        for s in segs:
            n = s.data
            s.data = b[pos:pos + n]
            if len(s.data) != n:
                raise ValueError("segment %d: truncated data" % s.number)
            pos += n
    return segs


def parse_file(b):
    """Annex D file -> (flags, [Seg])."""
    if b[:8] != FILE_ID:
        raise ValueError("no JBIG2 file header")
    flags = b[8]
    pos = 9 if flags & 2 else 13
    return flags, parse_segments(b, pos, bool(flags & 1))


def page_dims(segs):
    """(width, height) of the first page information segment; unknown height resolved by end of stripe."""
    w = h = None
    stripe_end = -1
    for s in segs:
        if s.type == SEG_PAGE_INFO and w is None:
            w, h = struct.unpack_from(">II", s.data, 0)
        elif s.type == SEG_END_OF_STRIPE and len(s.data) >= 4:
            stripe_end = max(stripe_end, struct.unpack_from(">I", s.data, 0)[0])
    if w is None:
        raise ValueError("no page information segment")
    if h == 0xFFFFFFFF:
        if stripe_end < 0:
            raise ValueError("page of unknown height without end-of-stripe segments")
        h = stripe_end + 1
    return w, h


def serialise(segs):
    out = bytearray()
    for s in segs:
        hdr = bytearray(s.header)
        hdr[-4:] = struct.pack(">I", len(s.data))  # unknown lengths become explicit
        out += hdr + s.data
    return bytes(out)


def file_to_embedded(b):
    """Annex D file -> (globals bytes or None, [(page number, stream bytes, width, height)])."""
    _, segs = parse_file(b)  # header flags (extended template, colour) are not carried over
    glob = [s for s in segs if s.page == 0 and s.type != SEG_END_OF_FILE]
    pages = []
    for p in sorted({s.page for s in segs if s.page != 0}):
        ps = [s for s in segs if s.page == p and s.type not in (SEG_END_OF_PAGE, SEG_END_OF_FILE)]
        if not any(s.type == SEG_PAGE_INFO for s in ps):
            continue  # e.g. only an end-of-file segment carrying a page association
        w, h = page_dims(ps)
        pages.append((p, serialise(ps), w, h))
    return (serialise(glob) if glob else None), pages


# --------------------------------------------------------------------------- PDF wrapper (poppler route)

def build_pdf(images, globals_bytes):
    """Minimal PDF: one page per (stream, width, height), each with one /JBIG2Decode image."""
    objs = {}
    n = len(images)
    # 1 catalog, 2 pages, 3 globals, then per image: page, content, image
    kids = []
    nxt = 4
    for i, (stream, w, h) in enumerate(images):
        pg, ct, im = nxt, nxt + 1, nxt + 2
        nxt += 3
        kids.append(pg)
        content = b"q %d 0 0 %d 0 0 cm /Im0 Do Q" % (w, h)
        objs[pg] = (b"<< /Type /Page /Parent 2 0 R /MediaBox [0 0 %d %d] "
                    b"/Resources << /XObject << /Im0 %d 0 R >> >> /Contents %d 0 R >>" % (w, h, im, ct))
        objs[ct] = b"<< /Length %d >>\nstream\n" % len(content) + content + b"\nendstream"
        parms = b" /DecodeParms << /JBIG2Globals 3 0 R >>" if globals_bytes is not None else b""
        objs[im] = (b"<< /Type /XObject /Subtype /Image /Width %d /Height %d /ColorSpace /DeviceGray "
                    b"/BitsPerComponent 1 /Filter /JBIG2Decode%s /Length %d >>\nstream\n"
                    % (w, h, parms, len(stream)) + stream + b"\nendstream")
    objs[1] = b"<< /Type /Catalog /Pages 2 0 R >>"
    objs[2] = b"<< /Type /Pages /Kids [%s] /Count %d >>" % (b" ".join(b"%d 0 R" % k for k in kids), n)
    g = globals_bytes or b""
    objs[3] = b"<< /Length %d >>\nstream\n" % len(g) + g + b"\nendstream"
    out = bytearray(b"%PDF-1.5\n%\xe2\xe3\xcf\xd3\n")
    offs = {}
    for k in sorted(objs):
        offs[k] = len(out)
        out += b"%d 0 obj\n" % k + objs[k] + b"\nendobj\n"
    xref = len(out)
    out += b"xref\n0 %d\n0000000000 65535 f \n" % (nxt)
    for k in range(1, nxt):
        out += b"%010d 00000 n \n" % offs[k]
    out += b"trailer\n<< /Size %d /Root 1 0 R >>\nstartxref\n%d\n%%%%EOF\n" % (nxt, xref)
    return bytes(out)


def pdfimages_pbms(pdf, tmp, only_jbig2=True):
    """Run pdfimages on pdf; return ([(w, h, raster, 1 = black)], diagnostic)."""
    rc, o, e = run(["pdfimages", "-list", pdf])
    if rc != 0:
        return None, "pdfimages -list: rc=%d %s" % (rc, tail(e))
    nums = []
    for line in o.decode("utf-8", "replace").splitlines()[2:]:
        f = line.split()
        if len(f) >= 9 and f[2] == "image":
            if not only_jbig2 or f[8] == "jbig2":
                nums.append(int(f[1]))
    prefix = os.path.join(tmp, "img")
    rc, o, e = run(["pdfimages", pdf, prefix])
    diag = tail(e)
    if rc != 0:
        return None, "pdfimages: rc=%d %s" % (rc, diag)
    files = sorted(n for n in os.listdir(tmp) if n.startswith("img-"))
    pages = []
    for idx in nums:
        name = "img-%03d.pbm" % idx
        if name not in files:
            return None, "pdfimages wrote no PBM for image %d (files: %s) %s" % (idx, " ".join(files[:6]), diag)
        with open(os.path.join(tmp, name), "rb") as f:
            for w, h, r in split_pbm(f.read()):
                pages.append((w, h, clear_padding(r, w)))
    return pages, diag


# --------------------------------------------------------------------------- oracles

def result(status, pages=None, detail="", **extra):
    r = {"status": status, "detail": detail}
    if pages is not None:
        r["pages"] = pages
        r["hash"] = doc_hash(pages)
    r.update(extra)
    return r


def oracle_jbig2dec(args, tmp):
    if not tool_path("jbig2dec"):
        return result("skipped", detail="jbig2dec not on PATH")
    if args.pdf:
        return result("unsupported", detail="jbig2dec reads no PDFs: extract the streams with "
                      "scripts/extract-pdf-jbig2.py, then use -e STREAM --globals G")
    out = os.path.join(tmp, "jbig2dec.pbm")
    cmd = ["jbig2dec", "-q", "--hash", "-t", "pbm", "-o", out]
    if args.embedded:
        cmd += ["-e"] + ([args.globals] if args.globals else []) + [args.embedded]
    else:
        cmd += [args.file]
    rc, o, e = run(cmd)
    m = re.search(rb"Hash of decoded document: ([0-9a-f]{40})", o)
    own = m.group(1).decode() if m else None
    pages = []
    if os.path.exists(out):
        with open(out, "rb") as f:
            pages = [(w, h, clear_padding(r, w)) for w, h, r in split_pbm(f.read())]
    detail = "rc=%d %s" % (rc, tail(e + o))
    # jbig2dec exits 0 even after a FATAL ERROR (it then writes what it has, e.g. a partial
    # page), so the message counts as a failure.
    if rc != 0 or not pages or b"FATAL ERROR" in e + o:
        return result("failed", pages if pages else None, detail, own_hash=own)
    r = result("ok", pages, detail, own_hash=own)
    if own and own != r["hash"]:
        r["status"] = "failed"
        r["detail"] += " | own hash %s differs from the PBM hash" % own
    return r


def oracle_poppler(args, tmp, data, globals_data, keep):
    if not tool_path("pdfimages"):
        return result("skipped", detail="pdfimages (poppler-utils) not on PATH")
    work = tempfile.mkdtemp(dir=tmp, prefix="poppler-")
    try:
        if args.pdf:
            pdf = args.pdf
        else:
            if args.embedded:
                w, h = page_dims(parse_segments(data, 0, True))
                images, glob = [(data, w, h)], globals_data
            else:
                glob, pg = file_to_embedded(data)
                images = [(s, w, h) for _, s, w, h in pg]
            if not images:
                return result("failed", detail="no page found in the stream")
            pdf = os.path.join(work, "wrap.pdf")
            with open(pdf, "wb") as f:
                f.write(build_pdf(images, glob))
            if keep:
                os.makedirs(keep, exist_ok=True)
                shutil.copy(pdf, os.path.join(keep, os.path.basename(args.embedded or args.file) + ".pdf"))
        out = os.path.join(work, "out")
        os.mkdir(out)
        pages, diag = pdfimages_pbms(pdf, out)
    except (ValueError, struct.error, IndexError) as ex:
        return result("unsupported", detail="cannot wrap into a PDF: %s" % ex)
    if pages is None:
        return result("failed", detail=diag)
    if not pages:
        return result("failed", detail="no JBIG2 image found " + diag)
    return result("ok", pages, diag)


def oracle_hayro(args, tmp):
    h = hayro_cmd()
    if not h:
        return result("skipped", detail="hayro-jbig2 CLI not on PATH (see the docstring for the contract)")
    if args.pdf:
        return result("unsupported", detail="hayro-jbig2 reads JBIG2 streams, not PDFs")
    out = os.path.join(tmp, "hayro.pbm")
    cmd = [h]
    if args.embedded:
        cmd += ["--embedded"] + (["--globals", args.globals] if args.globals else []) + [args.embedded]
    else:
        cmd += [args.file]
    rc, o, e = run(cmd + [out])
    pages = []
    if rc == 0 and os.path.exists(out):
        with open(out, "rb") as f:
            pages = [(w, h2, clear_padding(r, w)) for w, h2, r in split_pbm(f.read())]
    if rc != 0 or not pages:
        return result("failed", detail="rc=%d %s" % (rc, tail(e + o)))
    return result("ok", pages, "rc=0")


# --------------------------------------------------------------------------- main

def main(argv):
    ap = argparse.ArgumentParser(description="Decode a JBIG2 file or embedded stream with reference decoders.",
                                 formatter_class=argparse.RawDescriptionHelpFormatter, epilog=__doc__.split("\n\n", 2)[2])
    ap.add_argument("file", nargs="?", help="annex-D JBIG2 file")
    ap.add_argument("-e", "--embedded", metavar="STREAM", help="PDF-embedded stream (no file header)")
    ap.add_argument("--globals", metavar="G", help="its /JBIG2Globals stream")
    ap.add_argument("--pdf", metavar="PDF", help="a PDF: every /JBIG2Decode image (poppler only)")
    ap.add_argument("--oracle", action="append", choices=["jbig2dec", "poppler", "hayro", "all"])
    ap.add_argument("-o", "--out", metavar="DIR")
    ap.add_argument("--hash", action="store_true")
    ap.add_argument("--json", metavar="FILE")
    ap.add_argument("--keep-pdf", metavar="DIR")
    args = ap.parse_args(argv)
    modes = [x for x in (args.file, args.embedded, args.pdf) if x]
    if len(modes) != 1:
        ap.error("give exactly one of FILE, -e STREAM, --pdf PDF")
    if args.globals and not args.embedded:
        ap.error("--globals needs -e")
    src = modes[0]
    with open(src, "rb") as f:
        data = f.read()
    globals_data = None
    if args.globals:
        with open(args.globals, "rb") as f:
            globals_data = f.read()
    chosen = args.oracle or ["all"]
    names = ["jbig2dec", "poppler", "hayro"] if "all" in chosen else list(dict.fromkeys(chosen))

    summary = {
        "input": src,
        "sha256": hashlib.sha256(data).hexdigest(),
        "mode": "pdf" if args.pdf else "embedded" if args.embedded else "file",
        "globals": args.globals,
        "tools": versions(),
        "oracles": {},
    }
    tmp = tempfile.mkdtemp(prefix="decode-ref-")
    try:
        for n in names:
            if n == "jbig2dec":
                r = oracle_jbig2dec(args, tmp)
            elif n == "poppler":
                r = oracle_poppler(args, tmp, data, globals_data, args.keep_pdf)
            else:
                r = oracle_hayro(args, tmp)
            summary["oracles"][n] = r
    finally:
        shutil.rmtree(tmp, ignore_errors=True)

    if args.out:
        for n, r in summary["oracles"].items():
            if r.get("pages"):
                d = os.path.join(args.out, n)
                os.makedirs(d, exist_ok=True)
                for i, (w, h, raster) in enumerate(r["pages"], 1):
                    p = os.path.join(d, "page-%03d.pbm" % i)
                    with open(p, "wb") as f:
                        f.write(pbm_bytes(w, h, raster))
    produced = {n: r for n, r in summary["oracles"].items() if r.get("pages") and r["status"] == "ok"}
    hashes = {r["hash"] for r in produced.values()}
    summary["agree"] = (len(hashes) == 1) if len(produced) >= 2 else None
    for r in summary["oracles"].values():
        if "pages" in r:
            r["pages"] = [{"width": w, "height": h, "sha1": hashlib.sha1(raster).hexdigest()}
                          for w, h, raster in r["pages"]]
    if args.hash:
        for n, r in summary["oracles"].items():
            print("%s %s" % (n, r["hash"] if r["status"] == "ok" else r["status"]))
    if args.json or not args.hash:
        text = json.dumps(summary, indent=2)
        if not args.json or args.json == "-":
            print(text)
        else:
            with open(args.json, "w") as f:
                f.write(text + "\n")
    ran = [r for r in summary["oracles"].values() if r["status"] not in ("skipped", "unsupported")]
    if summary["agree"] is False:
        return 1
    if ran and not produced:
        return 3
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
