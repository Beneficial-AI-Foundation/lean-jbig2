#!/usr/bin/env python3
"""Generate JBIG2 files with jbig2enc (`jbig2`) for the differential set (task 5.9, Plan.md section 8).

jbig2enc (Adam Langley's encoder, command `jbig2`) codes bilevel pages with generic
regions, or with a symbol dictionary and text regions (symbol mode, `-s`), optionally
with refinement (`-r`).  Its streams are an independent producer's: this script renders a
few text-like pages, encodes them in every mode jbig2enc offers, and writes the files plus a
`manifest.tsv` in the format of `scripts/diff-generated.py`, which then decodes each file
with `lake exe page-dump --hash` and jbig2dec and compares:

    python3 -I scripts/gen-jbig2enc.py OUTDIR [--pages N] [--seed S] [--input FILE.pbm ...]
                                       [--jbig2 CMD] [--no-render]
    python3 -I scripts/diff-generated.py OUTDIR [-j JOBS]      # needs `lake build page-dump`

Pages.  `--pages N` (default 3) pages are rendered with the standard library only: lines
of words in a built-in 5x7 capital/digit font, scaled 2x or 3x, with a baseline jitter of
one pixel, one glyph in twenty with a flipped edge pixel (near-duplicate symbols: what
symbol classification and refinement are for) and a few specks.  `--input` adds binary PBM
(P4) pages of your own (e.g. a corpus page converted with `pdftoppm -mono`); `--no-render`
uses only those.  Every page is written as OUTDIR/pages/page-NNN.pbm.

Variants (each page on its own as `jbig2enc-<variant>-pNNN.jb2`; symbol modes also all pages
in one file, `jbig2enc-<variant>-all.jb2`, with the symbol dictionary shared as a global
segment):

    generic         jbig2 PAGE                  generic region (MQ), lossless
    generic-tpgd    jbig2 -d PAGE               generic region with TPGDON, lossless
    symbol          jbig2 -s PAGES              symbol dictionary + text region (lossy)
    symbol-t97      jbig2 -s -t 0.97 PAGES      stricter classification
    symbol-auto     jbig2 -s -a PAGES           automatic thresholding
    symbol-refine   jbig2 -s -r PAGES           with refinement (some jbig2enc versions refuse it)

The PDF mode (`-p`, embedded streams and a globals file) is not used: `page-dump` reads
files only until task 7.1.

Manifest.  One line per file: name, expected SHA-1 (the jbig2dec-compatible document hash:
every page's rows of ceil(width/8) bytes, MSB first, 1 = black, padding bits 0), reason
"-".  **jbig2enc 0.30 breaks 7.2.4 in multi-page symbol mode**: a page's own symbol
dictionary has retention bit 0 and the page's text region refers to it; the strict
`decodeFile` (and so `page-dump`) refuses such a file ("malformed", stage segmentGraph), while
jbig2dec and `DecodeOptions.graph.deadRefs` decode it (the same pages, checked when this
script was written).  Such files (found with `scripts/walk-segments.py`) are listed with the
expected hash "error" and that reason, so diff-generated.py counts them as known deviations.  For the lossless generic variants the expected hash is the input pages' own; when
jbig2dec is installed its decode is checked against it too (a difference is reported here
and left for diff-generated.py to flag).  For the lossy symbol variants the expected hash is
jbig2dec's decode (via `scripts/decode-ref.py`); without jbig2dec those files are written but
left out of the manifest, with a message.  A variant jbig2enc fails on is reported and
skipped.

jbig2enc missing.  When `jbig2` is not on PATH (and `--jbig2` / the environment variable
JBIG2ENC do not name one), the script prints how to install it and exits 0 without writing
anything.  Install:

    macOS (Homebrew):   brew install jbig2enc
    Debian / Ubuntu:    sudo apt-get install jbig2
    from source:        git clone https://github.com/agl/jbig2enc && cd jbig2enc &&
                        ./autogen.sh && ./configure && make && sudo make install
                        (needs Leptonica >= 1.74, e.g. `libleptonica-dev`, and autotools)

Exit 0 on success or a clean skip; 1 when no file could be produced with jbig2enc present;
2 on a usage error (an unreadable --input, a bad option).
"""

import argparse
import hashlib
import json
import os
import random
import shlex
import shutil
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DECODE_REF = [sys.executable, "-I", os.path.join(ROOT, "scripts", "decode-ref.py")]
WALKER = [sys.executable, "-I", os.path.join(ROOT, "scripts", "walk-segments.py")]
DEAD_REF = ("refers to a segment whose retention bit is 0 (7.2.4): the strict decoder refuses "
            "it; jbig2dec and DecodeOptions.graph.deadRefs decode it")

INSTALL = """jbig2enc (command `jbig2`) is not installed: nothing generated.
Install it, then run this script again:
    macOS (Homebrew):   brew install jbig2enc
    Debian / Ubuntu:    sudo apt-get install jbig2
    from source:        git clone https://github.com/agl/jbig2enc && cd jbig2enc &&
                        ./autogen.sh && ./configure && make && sudo make install
                        (needs Leptonica >= 1.74 and autotools)
or name the executable with --jbig2 CMD or the environment variable JBIG2ENC."""

# (name, options, lossless, symbol mode)
VARIANTS = [
    ("generic", [], True, False),
    ("generic-tpgd", ["-d"], True, False),
    ("symbol", ["-s"], False, True),
    ("symbol-t97", ["-s", "-t", "0.97"], False, True),
    ("symbol-auto", ["-s", "-a"], False, True),
    ("symbol-refine", ["-s", "-r"], False, True),
]

# A 5x7 font: seven rows of five bits (MSB = leftmost column).
FONT = {
    "A": [0x0E, 0x11, 0x11, 0x1F, 0x11, 0x11, 0x11], "B": [0x1E, 0x11, 0x11, 0x1E, 0x11, 0x11, 0x1E],
    "C": [0x0E, 0x11, 0x10, 0x10, 0x10, 0x11, 0x0E], "D": [0x1E, 0x11, 0x11, 0x11, 0x11, 0x11, 0x1E],
    "E": [0x1F, 0x10, 0x10, 0x1E, 0x10, 0x10, 0x1F], "F": [0x1F, 0x10, 0x10, 0x1E, 0x10, 0x10, 0x10],
    "G": [0x0E, 0x11, 0x10, 0x17, 0x11, 0x11, 0x0F], "H": [0x11, 0x11, 0x11, 0x1F, 0x11, 0x11, 0x11],
    "I": [0x0E, 0x04, 0x04, 0x04, 0x04, 0x04, 0x0E], "J": [0x07, 0x02, 0x02, 0x02, 0x02, 0x12, 0x0C],
    "K": [0x11, 0x12, 0x14, 0x18, 0x14, 0x12, 0x11], "L": [0x10, 0x10, 0x10, 0x10, 0x10, 0x10, 0x1F],
    "M": [0x11, 0x1B, 0x15, 0x15, 0x11, 0x11, 0x11], "N": [0x11, 0x11, 0x19, 0x15, 0x13, 0x11, 0x11],
    "O": [0x0E, 0x11, 0x11, 0x11, 0x11, 0x11, 0x0E], "P": [0x1E, 0x11, 0x11, 0x1E, 0x10, 0x10, 0x10],
    "Q": [0x0E, 0x11, 0x11, 0x11, 0x15, 0x12, 0x0D], "R": [0x1E, 0x11, 0x11, 0x1E, 0x14, 0x12, 0x11],
    "S": [0x0F, 0x10, 0x10, 0x0E, 0x01, 0x01, 0x1E], "T": [0x1F, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04],
    "U": [0x11, 0x11, 0x11, 0x11, 0x11, 0x11, 0x0E], "V": [0x11, 0x11, 0x11, 0x11, 0x11, 0x0A, 0x04],
    "W": [0x11, 0x11, 0x11, 0x15, 0x15, 0x15, 0x0A], "X": [0x11, 0x11, 0x0A, 0x04, 0x0A, 0x11, 0x11],
    "Y": [0x11, 0x11, 0x11, 0x0A, 0x04, 0x04, 0x04], "Z": [0x1F, 0x01, 0x02, 0x04, 0x08, 0x10, 0x1F],
    "0": [0x0E, 0x11, 0x13, 0x15, 0x19, 0x11, 0x0E], "1": [0x04, 0x0C, 0x04, 0x04, 0x04, 0x04, 0x0E],
    "2": [0x0E, 0x11, 0x01, 0x02, 0x04, 0x08, 0x1F], "3": [0x1F, 0x02, 0x04, 0x02, 0x01, 0x11, 0x0E],
    "4": [0x02, 0x06, 0x0A, 0x12, 0x1F, 0x02, 0x02], "5": [0x1F, 0x10, 0x1E, 0x01, 0x01, 0x11, 0x0E],
    "6": [0x06, 0x08, 0x10, 0x1E, 0x11, 0x11, 0x0E], "7": [0x1F, 0x01, 0x02, 0x04, 0x08, 0x08, 0x08],
    "8": [0x0E, 0x11, 0x11, 0x0E, 0x11, 0x11, 0x0E], "9": [0x0E, 0x11, 0x11, 0x0F, 0x01, 0x02, 0x0C],
}
WORDS = ["JBIG2", "TEXT", "REGION", "SYMBOL", "DICTIONARY", "LEAN", "PROOF", "DECODER", "PAGE",
         "HUFFMAN", "REFINEMENT", "AGGREGATE", "T88", "ANNEX", "2026", "MQ", "CODER", "STRIP"]


class Page:
    """A bilevel page: `rows[y][x]` is 1 for black."""

    def __init__(self, width, height):
        self.width, self.height = width, height
        self.rows = [[0] * width for _ in range(height)]

    def set(self, x, y, v=1):
        if 0 <= x < self.width and 0 <= y < self.height:
            self.rows[y][x] = v

    def raster(self):
        """Rows of ceil(width/8) bytes, MSB first, padding bits 0."""
        out = bytearray()
        for row in self.rows:
            for i in range(0, self.width, 8):
                b = 0
                for k in range(8):
                    b = (b << 1) | (row[i + k] if i + k < self.width else 0)
                out.append(b)
        return bytes(out)

    def pbm(self):
        return b"P4\n%d %d\n" % (self.width, self.height) + self.raster()


def read_pbm(path):
    """A binary PBM (P4) file as a Page (comments allowed in the header)."""
    with open(path, "rb") as fh:
        data = fh.read()
    fields, pos = [], 0
    while len(fields) < 3:
        while pos < len(data) and data[pos:pos + 1].isspace():
            pos += 1
        if data[pos:pos + 1] == b"#":
            while pos < len(data) and data[pos:pos + 1] != b"\n":
                pos += 1
            continue
        start = pos
        while pos < len(data) and not data[pos:pos + 1].isspace():
            pos += 1
        if start == pos:
            raise ValueError("truncated PBM header")
        fields.append(data[start:pos])
    if fields[0] != b"P4":
        raise ValueError("not a binary PBM (P4)")
    w, h = int(fields[1]), int(fields[2])
    pos += 1
    stride = (w + 7) // 8
    if len(data) < pos + stride * h or w <= 0 or h <= 0:
        raise ValueError("PBM raster too short or empty page")
    page = Page(w, h)
    for y in range(h):
        line = data[pos + y * stride:pos + (y + 1) * stride]
        page.rows[y] = [(line[x // 8] >> (7 - x % 8)) & 1 for x in range(w)]
    return page


def render(rng):
    """A text-like page (module doc)."""
    scale = rng.choice([2, 3])
    gw, gh = 5 * scale, 7 * scale
    adv, lead = gw + scale, gh + 3 * scale
    width = rng.randint(30, 60) * adv
    nlines = rng.randint(4, 9)
    page = Page(width + 2 * adv, nlines * lead + 2 * lead)
    for li in range(nlines):
        x, base = adv, lead + li * lead
        while True:
            word = rng.choice(WORDS)
            if x + len(word) * adv > width:
                break
            for ch in word:
                y0 = base + rng.choice([0, 0, 0, -1, 1])
                for r, bits in enumerate(FONT[ch]):
                    for c in range(5):
                        if bits >> (4 - c) & 1:
                            for dy in range(scale):
                                for dx in range(scale):
                                    page.set(x + c * scale + dx, y0 + r * scale + dy)
                if rng.random() < 0.05:
                    # flip one pixel on the glyph's edge: a near-duplicate symbol
                    page.set(x + rng.randrange(gw), y0 + rng.choice([0, gh - 1]),
                             rng.randrange(2))
                x += adv
            x += adv
    for _ in range(rng.randint(0, 6)):
        page.set(rng.randrange(page.width), rng.randrange(page.height))
    return page


def doc_hash(pages):
    h = hashlib.sha1()
    for p in pages:
        h.update(p.raster())
    return h.hexdigest()


def jbig2dec_hash(path):
    """jbig2dec's document hash of a file via decode-ref.py: ("ok", hash) or (status, detail)."""
    try:
        p = subprocess.run(DECODE_REF + ["--oracle", "jbig2dec", "--json", "-", path],
                           capture_output=True, timeout=600)
        r = json.loads(p.stdout.decode("utf-8", "replace"))["oracles"]["jbig2dec"]
    except (OSError, ValueError, KeyError, subprocess.TimeoutExpired) as e:
        return "failed", str(e)
    if r.get("status") == "ok":
        return "ok", r.get("own_hash") or r["hash"]
    return r.get("status", "failed"), r.get("detail", "")


def dead_refs(path):
    """Whether a segment refers to a segment that is not retained (its own retention bit is 0,
    or an earlier referrer released it, 7.2.4), from `scripts/walk-segments.py`; None when the
    walker fails."""
    try:
        p = subprocess.run(WALKER + [path], capture_output=True, timeout=600)
        segs = [json.loads(line) for line in p.stdout.decode("utf-8", "replace").splitlines()
                if line.strip()]
    except (OSError, ValueError, subprocess.TimeoutExpired):
        return None
    kept, released = {}, set()
    for sg in segs:
        if sg.get("kind") != "seg":
            continue
        refs, bits = sg["refs"], sg["retain"]
        if any(not kept.get(r, False) or r in released for r in refs):
            return True
        for k, r in enumerate(refs):
            if k + 1 < len(bits) and not bits[k + 1]:
                released.add(r)
        kept[sg["num"]] = bool(bits and bits[0])
    return False


def encode(jbig2, opts, inputs, out):
    """Runs jbig2enc writing the file to `out`; None on success, else the reason."""
    try:
        p = subprocess.run(jbig2 + opts + inputs, capture_output=True, timeout=600)
    except (OSError, subprocess.TimeoutExpired) as e:
        return str(e)
    if p.returncode != 0 or len(p.stdout) < 13 or not p.stdout.startswith(b"\x97JB2\r\n\x1a\n"):
        err = p.stderr.decode("utf-8", "replace").strip().splitlines()
        return f"exit {p.returncode}, {len(p.stdout)} bytes: {' | '.join(err[-2:])}"
    with open(out, "wb") as fh:
        fh.write(p.stdout)
    return None


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("outdir")
    ap.add_argument("--pages", type=int, default=3, help="rendered pages (default %(default)s)")
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--input", nargs="*", default=[], help="extra binary PBM (P4) pages")
    ap.add_argument("--no-render", action="store_true", help="use only the --input pages")
    ap.add_argument("--jbig2", default=None,
                    help="jbig2enc command (default: $JBIG2ENC, else `jbig2` on PATH)")
    a = ap.parse_args()

    cmd = a.jbig2 or os.environ.get("JBIG2ENC")
    if cmd:
        jbig2 = shlex.split(cmd)
        if not jbig2 or shutil.which(jbig2[0]) is None:
            print(f"jbig2enc command not found: {cmd}")
            print(INSTALL)
            return 0
    elif shutil.which("jbig2"):
        jbig2 = ["jbig2"]
    else:
        print(INSTALL)
        return 0

    pages = []
    try:
        for path in a.input:
            pages.append(read_pbm(path))
    except (OSError, ValueError) as e:
        print(f"cannot read --input page: {e}")
        return 2
    if not a.no_render:
        rng = random.Random(a.seed)
        pages += [render(rng) for _ in range(max(0, a.pages))]
    if not pages:
        print("no pages (--no-render without --input)")
        return 2

    out = os.path.abspath(a.outdir)
    pdir = os.path.join(out, "pages")
    os.makedirs(pdir, exist_ok=True)
    paths = []
    for i, p in enumerate(pages):
        path = os.path.join(pdir, "page-%03d.pbm" % i)
        with open(path, "wb") as fh:
            fh.write(p.pbm())
        paths.append(path)

    have_dec = shutil.which("jbig2dec") is not None
    if not have_dec:
        print("jbig2dec not installed: the lossy symbol-mode files are left out of the manifest")
    manifest, produced, failed, unlisted, mismatched, dead = [], 0, 0, 0, 0, 0
    for name, opts, lossless, symbol in VARIANTS:
        jobs = [("p%03d" % i, [paths[i]], [pages[i]]) for i in range(len(pages))]
        if symbol and len(pages) > 1:
            jobs.append(("all", paths, pages))
        for tag, inputs, pgs in jobs:
            fname = f"jbig2enc-{name}-{tag}.jb2"
            fpath = os.path.join(out, fname)
            why = encode(jbig2, opts, inputs, fpath)
            if why is not None:
                failed += 1
                print(f"jbig2enc failed on {fname}: {why}")
                continue
            produced += 1
            if dead_refs(fpath):
                # page-dump (strict) fails; diff-generated.py counts it as a known deviation
                dead += 1
                manifest.append((fname, "error", DEAD_REF))
                if have_dec and lossless:
                    st, h = jbig2dec_hash(fpath)
                    if st != "ok" or h != doc_hash(pgs):
                        mismatched += 1
                        print(f"jbig2dec does not return the input pages of {fname}: {st} {h}")
                continue
            if lossless:
                expected = doc_hash(pgs)
                if have_dec:
                    st, h = jbig2dec_hash(fpath)
                    if st != "ok" or h != expected:
                        mismatched += 1
                        print(f"jbig2dec does not return the input pages of {fname}: {st} {h}")
                manifest.append((fname, expected, "-"))
            elif have_dec:
                st, h = jbig2dec_hash(fpath)
                if st == "ok":
                    manifest.append((fname, h, "-"))
                else:
                    unlisted += 1
                    print(f"jbig2dec fails on {fname} ({st}: {h[-120:]}); not in the manifest")
            else:
                unlisted += 1
    with open(os.path.join(out, "manifest.tsv"), "w", encoding="utf-8") as fh:
        for fname, h, why in manifest:
            fh.write(f"{fname}\t{h}\t{why}\n")
    print(f"{len(pages)} pages, {produced} files from {' '.join(jbig2)} ({failed} variants failed); "
          f"manifest: {len(manifest)} files ({unlisted} left out, {dead} with references to "
          f"non-retained segments: expected to fail strictly); lossless files jbig2dec "
          f"decodes differently: {mismatched}. Next: python3 -I scripts/diff-generated.py {out}")
    return 0 if produced else 1


if __name__ == "__main__":
    sys.exit(main())
