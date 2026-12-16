"""Reproduce the T.88 (08/2018) Annex K TT2–TT7 audit. Run with python3 -I.

This is a witness for the six pinned files only. No sample software is run.
"""
import hashlib
import itertools
import json
from pathlib import Path
import runpy
import shutil
import struct
import tempfile
from types import SimpleNamespace

ROOT = Path(__file__).resolve().parents[1]
REF = runpy.run_path(str(ROOT / "scripts/decode-ref.py"))


def check(test, message):
    if not test:
        raise ValueError(message)


class Arithmetic:
    """Annex E for the first dictionaries. No internal FF, so use a bit cursor."""

    # A subset of Table E.1 sufficient for these tiny images.
    states = {
        0: (0x5601, 1, 1), 1: (0x3401, 2, 6), 2: (0x1801, 3, 9),
        3: (0x0ac1, 4, 12), 4: (0x0521, 5, 29), 5: (0x0221, 38, 33),
        6: (0x5601, 7, 6), 7: (0x5401, 8, 14), 8: (0x4801, 9, 14),
        9: (0x3801, 10, 14), 10: (0x3001, 11, 17), 14: (0x5601, 15, 14),
    }

    def __init__(self, data):
        check(data.index(255) == len(data) - 1, "expected final FF only")
        # Assume a marker after FF, supplying ones as in E.3.4.
        self.bits = itertools.chain((v >> i & 1 for v in data for i in range(7, -1, -1)),
                                    itertools.repeat(1))
        self.c = sum(next(self.bits) << i for i in range(14, -1, -1))
        self.a = 0x8000
        self.cx = {}

    def bit(self, context):
        state, mps = self.cx.get(context, (0, 0))
        q, nm, nl = self.states[state]
        upper = self.a - q
        low = self.c < q
        lps = low != (upper < q)
        self.a = q if low else upper
        if not low:
            self.c -= q
        if self.a < 0x8000:
            self.cx[context] = (nl if lps else nm, mps ^ (lps and state in (0, 6, 14)))
            while self.a < 0x8000:
                self.a <<= 1
                self.c = self.c * 2 + next(self.bits)
        return mps ^ lps

    def integer(self, label):
        """Table A.1, only the ranges reached here."""
        prev = 1

        def read():
            nonlocal prev
            bit = self.bit((label, prev))
            prev = (prev * 2 + bit) if prev < 256 else (256 | ((prev * 2 + bit) & 255))
            return bit

        sign = read()
        for k, (base, width) in enumerate(((0, 2), (4, 4), (20, 6), (84, 8), (340, 12), (4436, 32))):
            if k == 5 or read() == 0:
                break
        magnitude = base + sum(read() << i for i in reversed(range(width)))
        if sign and not magnitude:
            return None  # OOB
        return -magnitude if sign else magnitude

    def symbol(self, w, h):
        # Figure 3(a), nominal AT. Any fixed permutation labels contexts uniquely.
        pixels = {}
        for y in range(h):
            for x in range(w):
                context = tuple(pixels.get((x + dx, y + dy), 0)
                                for dy, row in [(0, range(-4, 0)), (-1, range(-3, 4)), (-2, range(-2, 3))]
                                for dx in row)
                pixels[x, y] = self.bit(context)


def dictionary(t, data):
    if t == 2:
        # B.5 delta height +8, B.3 delta width +5 then OOB, B.1 size 1, align.
        check(struct.unpack(">HII", data[:10]) == (0x15, 3, 3), "TT2 header")
        bits = "".join(f"{x:08b}" for x in data[10:15])
        check(bits == "1110100" "1110010" "111110" "00001" "0000000" "00100110", "TT2 bits")
        return "5x8 BMSIZE=1 horizontal + incomplete white run"
    check(struct.unpack(">H8b", data[:10]) == (0, 3, -1, -3, -1, 2, -2, -2, -2), "AT")
    exported, new = struct.unpack(">II", data[10:18])
    mq = Arithmetic(data[18:])
    sizes = []
    height = 0
    while len(sizes) < new:
        height += mq.integer("DH")
        width = 0
        start = len(sizes)
        while (delta := mq.integer("DW")) is not None:
            width += delta
            check(0 < width <= 6 and 0 < height <= 8 and len(sizes) < new, "symbol size")
            mq.symbol(width, height)
            sizes.append((width, height))
        check(len(sizes) > start, "empty class")
    runs = []
    for _ in range(40):
        runs.append(mq.integer("EX"))
        if runs[-1] != 0:
            break
    expected = [(5, 8), (6, 6), (6, 6)]
    if t == 5:
        expected = expected[:2]
    if t == 6:
        expected = expected[1:]
    check(sizes == expected and exported == new, "first symbol set")
    check(runs == ([0] * 7 + [-76] if t == 5 else [0] * 11 + [-5]), "IAEX trace")
    return f"{sizes} export={exported}/{new} IAEX={runs}"


def compare(path, stream, bmp):
    """Compare both external readers with the one-page, white-first 1-bpp BMP."""
    w, h = struct.unpack_from("<II", bmp, 18)
    check(bmp[54:62] == bytes.fromhex("ffffff0000000000"), "palette")
    stride = (w + 31) // 32 * 4
    raster = b"".join(bmp[i:i + (w + 7) // 8] for i in reversed(range(62, 62 + h * stride, stride)))
    reference = REF["clear_padding"](raster, w)

    def report(name, pages, detail):
        diff = "no comparable page"
        if pages and len(pages) == 1 and pages[0][:2] == (w, h):
            errors = sum((a ^ b).bit_count() for a, b in zip(reference, pages[0][2], strict=True))
            diff = f"{errors} different pixels"
        print(f"  {name}: {diff}, {detail}")

    with tempfile.TemporaryDirectory() as tmp:
        if shutil.which("jbig2dec"):
            out = Path(tmp) / "out.pbm"
            rc, _, err = REF["run"](["jbig2dec", "-v", "3", "-t", "pbm", "-o", out, path])
            pages = [(x, y, REF["clear_padding"](r, x))
                     for x, y, r in REF["split_pbm"](out.read_bytes())] if out.exists() else []
            warnings = [s for s in err.decode(errors="replace").splitlines()
                        if "FATAL" in s or "exporting more" in s]
            report("jbig2dec", pages, f"rc={rc} " + " ".join(warnings))
        else:
            print("  SKIP missing jbig2dec")
        args = SimpleNamespace(pdf=None, embedded=None)
        result = REF["oracle_poppler"](args, tmp, stream, None, None)
        report("Poppler", result.get("pages"), result["status"] + " " + result["detail"])


def main():
    root = ROOT / "corpus/files/t88-annex-k"
    if not root.exists():
        print("SKIP missing t88-annex-k")
        return
    manifest = json.loads((ROOT / "corpus/manifest.json").read_text())
    members = manifest["groups"]["t88-annex-k"]["files"][0]["members"]
    hashes = {Path(m["name"]).name: m["sha256"] for z in members for m in z.get("members", [])}

    def verified(name):
        data = (root / name).read_bytes()
        check(hashlib.sha256(data).hexdigest() == hashes[name], name)
        return data

    common = generic = None
    for t in range(2, 8):
        original = f"codeStreamTest{2 if t == 6 else 1}"
        stem = f"{original}_TT{t}"
        stream = verified(stem + ".jb2")
        bmp = verified(stem + "_TT00.bmp")
        check(bmp == verified(original + ".bmp"), stem + " reference")
        flags, segs = REF["parse_file"](stream)
        check([s.type for s in segs] == [48, 0] + ([0] if t == 5 else []) + [7, 39, 49], stem)
        check(all(s.header[5] == 0 for s in segs), stem + " references")
        check(int.from_bytes(segs[-3].data[19:23], "big") == 5, stem + " text")
        check(flags == 1 and segs[-2].data[17] == {4: 2, 7: 16}.get(t, 0), "generic flags")
        if t == 3:
            common = segs[1].data
            generic = segs[-2].data[26:]
        if t in (4, 7):
            check(common == segs[1].data, "same dictionary as TT3")
        if t == 7:
            check(generic == segs[-2].data[42:] and len(generic) == 113, "same generic data as TT3")
        if t == 5:
            check(struct.unpack(">II", segs[2].data[14:22]) == (3, 1), "second dictionary")
        print(stem, dictionary(t, segs[1].data), "text references=0 instances=5")
        compare(root / (stem + ".jb2"), stream, bmp)


if __name__ == "__main__":
    main()
