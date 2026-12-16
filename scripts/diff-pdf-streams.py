#!/usr/bin/env python3
"""PDF corpus differential: every `pdf_jbig2` stream through our decoder and two oracles
(task 7.3; Plan.md sections 8.4, 9; milestone M7).

For every image of the manifest's `pdf_jbig2` group (`jbig2_extract.images`: 160 embedded
streams, 11 with a `/JBIG2Globals` stream; extracted first with
`scripts/extract-pdf-jbig2.py --manifest` when a file is missing) run

  * ours: `LEAN --embedded STREAM [GLOBALS] -o OUT.pbm` (`--lean-cmd`, default
    `lake exe page-dump`; `JBIG2.decodeEmbedded`, strict options), and when that refuses
    the stream (exit 1) again with `--lenient` (`DecodeOptions.lenient`);
  * jbig2dec: `scripts/decode-ref.py --oracle jbig2dec -e STREAM --globals G`
    (`jbig2dec -e`);
  * poppler, the second oracle of independent lineage (task 0.7): `scripts/decode-ref.py
    --oracle poppler -e STREAM --globals G`, which wraps the stream into a one-image PDF
    (width and height from the page information segment) and runs `pdfimages`.

The globals are paired through the manifest (`globals.path`), never by file name.  Pages
are compared as pixels: SHA-1 of the page raster with the padding bits cleared (decode-ref.py's
`hash`; our PBM is cleared the same way), since jbig2dec writes padding = the page's default
pixel and poppler zeros.  Our page's dimensions are checked against the image dictionary's
`/Width` and `/Height`.

Classes (one per stream):

  both       identical to jbig2dec and to poppler, dimensions = the dictionary;
  jbig2dec   identical to jbig2dec, dimensions = the dictionary; poppler differs or fails
             on a stream using a feature it is known to get wrong (task 0.7,
             docs/performance.md: MMR generic regions, refinement regions, halftones, the
             extended template; POPPLER_WEAK);
  known      a recorded deviation (KNOWN_PDF below, or the stream's `reference` -- the
             file-format stream it wraps -- is on scripts/diff-pages.py's KNOWN list): when it
             names an equivalent stream, our page must equal jbig2dec's page of that stream;
             when it expects a refusal, we must refuse; a dimension mismatch must be the
             recorded one;
  lenient    the strict options refuse the stream, the lenient ones decode it to jbig2dec's
             page (dimensions = the dictionary), and the stream is on LENIENT_PDF (dead
             references, ...: see docs/deviations-from-spec.md §2);
  unexplained anything else (including poppler differing on a feature not on POPPLER_WEAK,
             or a lenient-only stream not on LENIENT_PDF).

Usage (from the repository root; standard library only; needs `lake build page-dump`):
    python3 -I scripts/diff-pdf-streams.py [--lean-cmd CMD] [--only SUBSTR] [--no-poppler]
                                           [--report FILE.json] [-j JOBS] [-v]
Exit 0 iff no stream is unexplained (also when jbig2dec or the corpus is missing: skipped
with a message); 1 otherwise; 2 on a usage error.  Without pdfimages the poppler column is
skipped (the class `both` is then reported as `jbig2dec`, with "poppler skipped").
"""

import argparse
import concurrent.futures
import hashlib
import importlib.util
import json
import os
import shlex
import shutil
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FILES = os.path.join(ROOT, "corpus", "files")
MANIFEST = os.path.join(ROOT, "corpus", "manifest.json")
DECODE_REF = [sys.executable, "-I", os.path.join(ROOT, "scripts", "decode-ref.py")]
EXTRACT = [sys.executable, "-I", os.path.join(ROOT, "scripts", "extract-pdf-jbig2.py"),
           "--manifest"]


sys.dont_write_bytecode = True  # the modules below are loaded from scripts/: no __pycache__


def load(name, file):
    spec = importlib.util.spec_from_file_location(name, os.path.join(ROOT, "scripts", file))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


DIFF_PAGES = load("diff_pages", "diff-pages.py")    # KNOWN: file-format known deviations
DREF = load("decode_ref", "decode-ref.py")          # parse_segments, split_pbm, clear_padding

# Features on which poppler (pdfimages 25.03) is no oracle (task 0.7, docs/performance.md:
# wrong on 042_3 MMR generic, 042_24 refinement, 35/38 T.89 halftones; ignores the
# extended-template flag).
POPPLER_WEAK = {
    "mmr-generic": "MMR generic region (0.7: 042_3 wrong)",
    "refinement": "refinement region (0.7: 042_24 wrong)",
    "halftone": "halftone region (0.7: 35/38 T.89 halftones wrong)",
    "ext-template": "extended template (poppler ignores the flag)",
}

EQUIV_042 = "artifex-tests/jbig2/042_1.jb2"
# Stream path substring -> (reason, expectation).  Expectation: ("equiv", path under
# corpus/files) = our page must equal jbig2dec's page of that file-format stream;
# ("refuse",) = we must refuse it (strict and lenient); ("dims", w, h) = we decode it to
# jbig2dec's page, whose size (w, h) differs from the dictionary.
KNOWN_PDF = {
    "pdf.js/test/pdfs/jbig2_file_header/":
        ("the embedded stream starts with a JBIG2 file header (ISO 32000 7.4.7 forbids it); "
         "decodeEmbedded and jbig2dec 0.20 -e refuse it; reject in both modes", ("refuse",)),
    "pdfium/testing/resources/pixel/bug_867501/":
        ("wrong /Length: the stream is cut before its region data (Gotchas 0.8); jbig2dec: "
         "'page has no image'", ("refuse",)),
    "pdfium/testing/resources/bug_674771/":
        ("/Width /Height 400x400, page information 3562x851 (Gotchas 0.8); checkDims b = 4 "
         "is the consumer's signal", ("dims", 3562, 851)),
    "pdf.js/test/pdfs/issue20439/":
        (DIFF_PAGES.LONGREFS + " (a text region referring to 5 symbol dictionaries); it codes "
         "SerenityOS's bitmap.jbig2 page, as poppler decodes it",
         ("equiv", "serenity/Tests/LibGfx/test-inputs/jbig2/bitmap.jbig2")),
    "artifex-tests/pdf/Jbig2_042_13/":
        ("refused by us (symbolDict b = 1: OOB where the one-instance refinement/aggregate "
         "symbol data needs a value) and by jbig2dec 0.20 (FATAL 'OOB in single "
         "refinement/aggregate coded symbol data'; its published checksum is the white page "
         "known_WHITE_PAGE_DECODED); poppler: the white page with symbol-dictionary errors; as "
         "the file-format 042_13.jb2 (Tests/AnnexH.lean refDeviations); reject draft coding",
         ("refuse",)),
    "artifex-tests/pdf/Jbig2_042_14/":
        ("refused by us (huffman: the Huffman variant of 042_13) and by jbig2dec 0.20 (FATAL "
         "'invalid number of symbols in aggregate glyph', white page); poppler: the white "
         "page; as the file-format 042_14.jb2 (Tests/AnnexH.lean refDeviations); reject draft coding",
         ("refuse",)),
}

SERENITY = "serenity/Tests/LibGfx/test-inputs/jbig2/"
# The page a stream is known to code, independently of jbig2dec and poppler, as a
# file-format stream whose jbig2dec page equals the published image: (prefix of the
# `reference` stream, stream coding the expected page, why).
EXPECTED = [
    (SERENITY + "bitmap", SERENITY + "bitmap.jbig2",
     "SerenityOS TestImageDecoder: every bitmap-*.jbig2 decodes to bmp/bitmap.bmp"),
    ("artifex-tests/jbig2/042_", EQUIV_042,
     "every UBC 042_* stream codes 042.bmp (= known_042_DECODED)"),
    ("artifex-tests/jbig2/amb_", "artifex-tests/jbig2/amb_1.jb2",
     "every UBC amb_* stream codes amb.bmp (= known_amb_DECODED)"),
]

# Recorded poppler deviations on streams without a POPPLER_WEAK feature or an EXPECTED page
# (path substring -> reason).
POPPLER_KNOWN = {
    "pdf.js/test/pdfs/issue17871_top_right/":
        "poppler: 'Previous segment handler read too many bytes', blank page (jbig2dec: "
        "SerenityOS's bitmap.bmp)",
    "pdf.js/test/pdfs/issue17871_bottom_right/":
        "poppler: 'Previous segment handler read too many bytes', blank page (jbig2dec: "
        "SerenityOS's bitmap.bmp)",
}

# Streams that only the lenient options decode (path substring -> reason).
LENIENT_PDF = {
    "pdf.js/test/pdfs/issue17871_top_right/":
        "refers to a segment whose retention bits released it (deadReference; Gotchas 1.6)",
    "pdf.js/test/pdfs/issue17871_bottom_right/":
        "refers to a segment whose retention bits released it (deadReference; Gotchas 1.6)",
}


def run(cmd, timeout=900):
    try:
        p = subprocess.run(cmd, cwd=ROOT, capture_output=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return None, b"", b"<timeout>"
    except OSError as e:
        return None, b"", f"<cannot run: {e}>".encode()
    return p.returncode, p.stdout, p.stderr


def entries():
    with open(MANIFEST) as f:
        m = json.load(f)
    out = []
    for fe in m["groups"]["pdf_jbig2"]["files"]:
        for im in (fe.get("jbig2_extract") or {}).get("images", []):
            g = im.get("globals")
            ref = im.get("reference")
            out.append({
                "name": im["stream"]["path"],
                "pdf": fe["path"],
                "stream": os.path.join(FILES, im["stream"]["path"]),
                "globals": os.path.join(FILES, g["path"]) if g else None,
                "width": im["width"], "height": im["height"],
                "image_mask": im.get("image_mask"), "decode": im.get("decode"),
                "reference": ref["path"] if ref else None,
            })
    return out


def features(e):
    """Poppler-relevant coding features of the stream and its globals."""
    fs = set()
    for path in (e["globals"], e["stream"]):
        if not path:
            continue
        with open(path, "rb") as f:
            data = f.read()
        try:
            segs = DREF.parse_segments(data, 0, True)
        except (ValueError, IndexError, DREF.struct.error):  # a malformed stream
            fs.add("unparsed")
            continue
        for s in segs:
            d = s.data
            if s.type in (36, 38, 39) and len(d) > 17:
                if d[17] & 1:
                    fs.add("mmr-generic")
                if d[17] & 0x10:
                    fs.add("ext-template")
            elif s.type in (40, 42, 43):
                fs.add("refinement")
            elif s.type in (16, 20, 22, 23):
                fs.add("halftone")
    return fs


def pixel_hash(pages):
    h = hashlib.sha1()
    for w, _, r in pages:
        h.update(DREF.clear_padding(r, w))
    return h.hexdigest()


def ours(lean, e, lenient):
    """("ok", w, h, hash) | ("error", msg) | ("crash", msg)."""
    with tempfile.TemporaryDirectory(prefix="diff-pdf-") as d:
        out = os.path.join(d, "page.pbm")
        cmd = lean + (["--lenient"] if lenient else []) + ["--embedded", e["stream"]]
        cmd += ([e["globals"]] if e["globals"] else []) + ["-o", out]
        code, o, err = run(cmd)
        msg = (err.decode("utf-8", "replace").strip().splitlines() or ["<no message>"])[-1]
        if code == 1:
            return ("error", msg)
        if code != 0 or not os.path.exists(out):
            return ("crash", f"exit {code}: {msg}")
        try:
            with open(out, "rb") as f:
                pages = DREF.split_pbm(f.read())
        except ValueError as ex:
            return ("crash", f"bad PBM: {ex}")
    if len(pages) != 1:
        return ("crash", f"{len(pages)} pages in the PBM")
    w, h, _ = pages[0]
    return ("ok", w, h, pixel_hash(pages))


def oracle(name, stream, globals_=None, embedded=True):
    """decode-ref.py for one oracle: ("ok", [(w, h)], hash) | ("failed", detail) |
    ("skipped", detail)."""
    cmd = DECODE_REF + ["--oracle", name, "--json", "-"]
    cmd += (["-e", stream] + (["--globals", globals_] if globals_ else [])) if embedded else [stream]
    code, out, err = run(cmd)
    try:
        r = json.loads(out.decode())["oracles"][name]
    except (ValueError, KeyError):
        return ("failed", f"decode-ref.py exit {code}: {err.decode('utf-8', 'replace')[-200:]}")
    st, detail = r.get("status"), r.get("detail", "")
    dims = [(p["width"], p["height"]) for p in r.get("pages") or []]
    if st == "skipped":
        return ("skipped", detail)
    # jbig2dec: decode-ref marks a page "failed" when jbig2dec's own hash (padding = default
    # pixel) differs from the cleared-padding hash; without a FATAL that is padding only.
    padding_only = (name == "jbig2dec" and st == "failed" and "differs from the PBM hash" in
                    detail and "FATAL" not in detail and detail.startswith("rc=0"))
    if (st == "ok" or padding_only) and r.get("hash"):
        return ("ok", dims, r["hash"])
    i = detail.find("FATAL ERROR")
    if i >= 0:
        detail = detail[i:].split(" | ")[0]
    return ("failed", detail[:160] or st)


def lookup(table, name):
    for k, v in table.items():
        if k in name:
            return v
    return None


def equivalent_of(e):
    """(reason, path under corpus/files) of an equivalent stream for a known jbig2dec gap."""
    k = lookup(KNOWN_PDF, e["name"])
    if k and k[1][0] == "equiv":
        return k[0], k[1][1]
    if e["reference"]:
        base = os.path.basename(e["reference"])
        if base in DIFF_PAGES.KNOWN:
            reason, other = DIFF_PAGES.KNOWN[base]
            if other:
                return reason, os.path.join(os.path.dirname(e["reference"]), other)
    return None


def jbig2dec_file(path, cache):
    """jbig2dec's page of a file-format stream under corpus/files (cached)."""
    if path not in cache:
        cache[path] = oracle("jbig2dec", os.path.join(FILES, path), embedded=False)
    return cache[path]


def expected_of(e):
    """(stream coding the expected page, why) or None (EXPECTED)."""
    for prefix, stream, why in EXPECTED:
        if e["reference"] and e["reference"].startswith(prefix):
            return stream, why
    return None


def pp_detail(pp):
    return pp[1] if pp[0] != "ok" else "pixels"


def poppler_excuse(e, feats, pp, ours_hash, cache):
    """Why poppler's differing page is not evidence against ours, or None."""
    weak = sorted(feats & POPPLER_WEAK.keys())
    if weak:
        return f"{', '.join(POPPLER_WEAK[w] for w in weak)} ({pp_detail(pp)})"
    exp = expected_of(e)
    if exp is not None:
        ref = jbig2dec_file(exp[0], cache)
        if ref[0] == "ok" and ref[2] == ours_hash and not (pp[0] == "ok" and pp[2] == ref[2]):
            return f"poppler's page is not the expected one ({exp[1]})"
    k = lookup(POPPLER_KNOWN, e["name"])
    if k:
        return k
    return None


def classify(lean, e, use_poppler, cache):
    name = e["name"]
    rec = {"name": name, "pdf": e["pdf"], "dict": [e["width"], e["height"]]}
    s = ours(lean, e, False)
    lenient_only = False
    strict_err = None
    if s[0] == "error":
        strict_err = s[1]
        s2 = ours(lean, e, True)
        if s2[0] == "ok":
            lenient_only = True
        s = s2 if s2[0] != "error" else s
    rec["ours"] = list(s)
    rec["strict_error"] = strict_err
    jb = oracle("jbig2dec", e["stream"], e["globals"])
    pp = oracle("poppler", e["stream"], e["globals"]) if use_poppler else ("skipped", "--no-poppler")
    rec["jbig2dec"] = list(jb)
    rec["poppler"] = list(pp)
    feats = features(e)
    rec["features"] = sorted(feats)

    def done(cls, why):
        rec["class"] = cls
        rec["why"] = why
        return rec

    if s[0] == "crash":
        return done("unexplained", f"our decoder crashed: {s[1]}")
    ok = s[0] == "ok"
    dims_ok = ok and (s[1], s[2]) == (e["width"], e["height"])
    same_jb = ok and jb[0] == "ok" and jb[2] == s[3]
    same_pp = ok and pp[0] == "ok" and pp[2] == s[3]
    rec["same_jbig2dec"], rec["same_poppler"], rec["dims_ok"] = same_jb, same_pp, dims_ok
    pnote = ("poppler skipped" if pp[0] == "skipped" else "= poppler" if same_pp
             else "poppler fails" if pp[0] != "ok" else "poppler differs" if ok
             else "poppler decodes")
    known = lookup(KNOWN_PDF, name)

    if ok and same_jb and dims_ok:
        if lenient_only:
            reason = lookup(LENIENT_PDF, name)
            if reason is None:
                return done("unexplained", f"strict refuses ({strict_err}), lenient = jbig2dec; "
                            "not on LENIENT_PDF")
            return done("lenient", f"strict refuses ({strict_err}); lenient = jbig2dec, "
                        f"{pnote} -- {reason}")
        if same_pp:
            return done("both", "identical to jbig2dec and poppler")
        if pp[0] == "skipped":
            return done("jbig2dec", "= jbig2dec; poppler skipped")
        excuse = poppler_excuse(e, feats, pp, s[3], cache)
        if excuse:
            return done("jbig2dec", f"= jbig2dec; {pnote}: {excuse}")
        return done("unexplained", f"= jbig2dec but {pnote} ({pp_detail(pp)}); features "
                    f"{sorted(feats)} not on POPPLER_WEAK, our page is not an EXPECTED page "
                    "that poppler misses, not on POPPLER_KNOWN")

    # a disagreement with jbig2dec, a refusal or a dimension mismatch
    if not ok:
        why = f"we refuse ({s[1]}); jbig2dec {jb[0]}"
    elif not same_jb:
        why = (f"page {s[1]}x{s[2]} differs from jbig2dec's" if jb[0] == "ok"
               else f"jbig2dec fails ({jb[1]})")
    else:
        why = f"page {s[1]}x{s[2]} = jbig2dec, dictionary {e['width']}x{e['height']}"
    why += f", {pnote}"
    if lenient_only:
        why += f"; strict refuses ({strict_err})"
    if known and known[1][0] == "refuse":
        if not ok:
            return done("known", f"{why} -- {known[0]}")
        return done("unexplained", f"{why} -- expected a refusal ({known[0]})")
    if known and known[1][0] == "dims":
        if ok and same_jb and (s[1], s[2]) == tuple(known[1][1:]):
            return done("known", f"{why} -- {known[0]}")
        return done("unexplained", f"{why} -- expected {known[1][1]}x{known[1][2]} = "
                    f"jbig2dec ({known[0]})")
    eq = equivalent_of(e)
    if eq is not None and ok and dims_ok:
        reason, other = eq
        o = jbig2dec_file(other, cache)
        if o[0] == "ok" and o[2] == s[3]:
            if lenient_only and lookup(LENIENT_PDF, name) is None:
                return done("unexplained", f"{why}; = jbig2dec's {os.path.basename(other)} but "
                            "strict refuses and not on LENIENT_PDF")
            return done("known", f"{why} -- {reason}; our page = jbig2dec's "
                        f"{os.path.basename(other)}")
        return done("unexplained", f"{why} -- known jbig2dec gap ({reason}) but our page != "
                    f"jbig2dec's {os.path.basename(other)} ({o[0]})")
    return done("unexplained", why)


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--lean-cmd", default="lake exe page-dump",
                    help="command decoding with --embedded STREAM [GLOBALS] -o OUT.pbm "
                         "[--lenient] (default: %(default)s)")
    ap.add_argument("--only", default=None, help="only streams whose path contains SUBSTR")
    ap.add_argument("--no-poppler", action="store_true", help="skip the poppler oracle")
    ap.add_argument("--report", metavar="FILE", help="write every stream's record as JSON")
    ap.add_argument("-j", "--jobs", type=int, default=os.cpu_count() or 1)
    ap.add_argument("-v", "--verbose", action="store_true")
    a = ap.parse_args()
    if not os.path.isfile(MANIFEST):
        print("corpus/manifest.json missing", file=sys.stderr)
        return 2
    code, _, _ = run(["jbig2dec", "--version"])
    if code != 0:
        print("jbig2dec not installed: comparison skipped")
        return 0
    es = [e for e in entries() if a.only is None or a.only in e["name"]]
    missing = [e for e in es if not os.path.isfile(e["stream"])
               or (e["globals"] and not os.path.isfile(e["globals"]))]
    if missing:
        print(f"{len(missing)} extracted streams missing: running extract-pdf-jbig2.py --manifest")
        run(EXTRACT, timeout=3600)
        missing = [e for e in es if not os.path.isfile(e["stream"])
                   or (e["globals"] and not os.path.isfile(e["globals"]))]
        if len(missing) == len(es):
            print("pdf_jbig2 corpus absent (python3 -I scripts/fetch-corpus.py --group pdf_jbig2):"
                  " comparison skipped")
            return 0
        for e in missing:
            print(f"MISSING {e['name']} (not extracted; counted as unexplained)")
    use_poppler = not a.no_poppler and shutil.which("pdfimages") is not None
    if not a.no_poppler and not use_poppler:
        print("pdfimages (poppler-utils) not installed: poppler column skipped")
    lean = shlex.split(a.lean_cmd)
    todo = [e for e in es if e not in missing]
    cache = {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, a.jobs)) as ex:
        recs = list(ex.map(lambda e: classify(lean, e, use_poppler, cache), todo))
    counts = {}
    for r in recs:
        counts[r["class"]] = counts.get(r["class"], 0) + 1
        if r["class"] != "both" or a.verbose:
            tag = "DIFFER" if r["class"] == "unexplained" else r["class"]
            print(f"{tag} {r['name']}: {r['why']}")
    unexplained = counts.get("unexplained", 0) + len(missing)
    pp_ok = sum(r["same_poppler"] for r in recs if "same_poppler" in r)
    pp_fail = sum(1 for r in recs if r["poppler"][0] == "failed")
    pp_diff = sum(1 for r in recs if r["poppler"][0] == "ok" and not r.get("same_poppler"))
    print(f"{len(es)} streams ({sum(1 for e in es if e['globals'])} with globals): "
          f"{counts.get('both', 0)} identical to jbig2dec and poppler, "
          f"{counts.get('jbig2dec', 0)} identical to jbig2dec only (poppler known-weak or "
          f"skipped), {counts.get('known', 0)} known deviations, {counts.get('lenient', 0)} "
          f"strict refusals decoded by lenient, {unexplained} unexplained")
    if use_poppler:
        print(f"poppler: {pp_ok} = our page, {pp_diff} differ, {pp_fail} fail")
    if a.report:
        with open(a.report, "w") as f:
            json.dump(recs, f, indent=1)
            f.write("\n")
    return 1 if unexplained else 0


if __name__ == "__main__":
    sys.exit(main())
