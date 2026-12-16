"""Audit T.88 (08/2018) H.1 and Annex K TT1. See docs/annex-h-audit.md."""
import hashlib
import io
from pathlib import Path
import re
import shutil
import struct
import subprocess
import sys
import tempfile
from xml.etree import ElementTree
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[1]
FILES = ROOT / "corpus/files"
K = FILES / "t88-annex-k"
H1 = FILES / "jbig2dec/annex-h.jbig2"
TT1 = K / "codeStreamTest1_TT1.jb2"
SIZES = [(64, 56), (64, 56), (37, 8)]


def check(condition, message):
    if not condition:
        raise SystemExit("FAIL " + message)


def run(*args, **kwargs):
    return subprocess.check_output(args, cwd=ROOT, **kwargs)


def listing(pdf):
    text = run("pdftotext", "-layout", "-f", "141", "-l", "142", "-", "-", input=pdf)
    block = text.split(b"The datastream is:")[1].split(b"The datastream is decoded")[0]
    raw = bytearray()
    for off, row in re.findall(rb"(?m)^ *([0-9A-F]{4}): ([0-9A-F ]+)", block):
        check(int(off, 16) == len(raw), "gap in PDF listing")
        raw.extend(bytes.fromhex(row.decode()))
    check(len(raw) == 860 and raw == H1.read_bytes(), "H.1 differs from annex-h.jbig2")
    return raw


def trace(raw, tt1):
    """Specialized to the two ID tables and the B.8 branches reached here."""
    bits = "".join(f"{v:08b}" for v in raw[155:179])
    lengths = [int(bits[i:i+4], 2) for i in range(0, 140, 4)]
    run = [i for i, n in enumerate(lengths) if n]
    check(run == ([0, 1] if tt1 else [1, 2]) and sum(lengths) == 2, "run table")
    ids = [run[int(b)] for b in bits[140:143]]
    check(ids == ([1, 1, 0] if tt1 else [2, 2, 1]), "ID lengths")
    codes = {"0": 0, "1": 1} if tt1 else {"10": 0, "11": 1, "0": 2}
    bits = bits[144:]  # byte align after the three run codes
    check(bits[:12] == "010" + "0" * 9, "initial DT, DT and DFS")
    pos = 12
    events = []
    while pos < len(bits):
        curt = int(bits[pos:pos+2], 2)
        pos += 2
        code = next(c for c in codes if bits.startswith(c, pos))
        pos += len(code)
        ds = None
        if pos < len(bits):
            for prefix, base, extra in [("00", 0, 1), ("01", "OOB", 0), ("100", 4, 4),
                                        ("11100", 134, 7), ("11010", 2, 0)]:
                if bits.startswith(prefix, pos):
                    pos += len(prefix)
                    ds = base + int(bits[pos:pos+extra], 2) if extra else base
                    pos += extra
                    break
        events.append((curt, codes[code], ds, pos))
        if ds == "OOB":
            break
    print("TT1" if tt1 else "H.1", ids, "(CURT, ID, following IDS, bits consumed)", events)
    check((tt1 and len(events) == 4 and events[-1][2:] == (None, 48)) or
          (not tt1 and len(events) == 5 and events[-1][2:] == ("OOB", 44)), "text trace")


def pixels(w, h, data, stride):
    return {(x, y) for y in range(h) for x in range(w)
            if data[y*stride + x//8] & (128 >> (x % 8))}


def bmp(name, w, h):
    data = (K / name).read_bytes()
    check(data[:2] == b"BM" and struct.unpack_from("<IIHHI", data, 18) == (w, h, 1, 1, 0)
          and data[54:62] == b"\xff\xff\xff\0\0\0\0\0", name)
    off = int.from_bytes(data[10:14], "little")
    stride = (w + 31) // 32 * 4
    return {(x, h-1-y) for x, y in pixels(w, h, data[off:], stride)}


def pbms(data):
    result = []
    for w, h in SIZES:
        magic, size, data = data.split(b"\n", 2)
        check(magic == b"P4" and size == f"{w} {h}".encode(), "PBM header")
        stride = (w+7) // 8
        check(len(data) >= h*stride, "short PBM")
        result.append(pixels(w, h, data, stride))
        data = data[h*stride:]
    check(not data, "extra PBM data")
    return result


def compare(label, images, refs, expected=(0, 0, 0)):
    diffs = tuple(len(a ^ b) for a, b in zip(images, refs))
    print(label, "differing pixels per page", diffs)
    check(diffs == expected, label)


def rendered(pdf, page, w, h, left, top, width, height):
    """Grid bounds in the pinned PDF rendered at 144 dpi (including outer rules)."""
    pgm = run("pdftoppm", "-gray", "-r", "144", "-singlefile", "-f", page, "-l", page,
              "-", input=pdf)
    magic, size, maximum, data = pgm.split(b"\n", 3)
    check((magic, maximum) == (b"P5", b"255"), "PGM header")
    stride = int(size.split()[0])
    return {(x, y) for y in range(h) for x in range(w)
            if data[(top + (2*y+1)*height//(2*h))*stride + left + (2*x+1)*width//(2*w)] < 128}


def box(xfrm, origin="off", extent="ext"):
    off = xfrm.find("{*}" + origin)
    size = xfrm.find("{*}" + extent)
    return tuple(map(int, [off.get("x"), off.get("y"), size.get("cx"), size.get("cy")]))


def rectangles(group, transform):
    """DrawingML paint order. H.1 has a nested group with its own coordinate system."""
    def apply(rect):
        x, y, w, h = rect
        dx, dy, sx, sy = transform
        return dx+x*sx, dy+y*sy, w*sx, h*sy

    for item in group:
        if item.tag.endswith("}grpSp"):
            tr = item.find("{*}grpSpPr/{*}xfrm")
            x, y, w, h = apply(box(tr))
            u, v, a, b = box(tr, "chOff", "chExt")
            yield from rectangles(item, (x-u*w/a, y-v*h/b, w/a, h/b))
        if item.tag.endswith("}wsp"):
            props = item.find("{*}spPr")
            if props.find("{*}prstGeom").get("prst") != "rect":
                continue  # grid rules
            colour = props.find("{*}solidFill/{*}srgbClr")
            fill = colour.get("val") if colour is not None else None
            yield apply(box(props.find("{*}xfrm"))), fill


def drawing(document, caption, w, h):
    previous = None
    for para in document.iterfind(".//{*}p"):
        if "".join(para.itertext()).startswith(caption):
            break
        previous = para
    else:
        raise SystemExit("Missing " + caption)
    shapes = list(rectangles(previous.find(".//{*}wgp"), (0, 0, 1, 1)))
    frames = [r for r, colour in shapes if colour is None]
    check(len(frames) == 2, "outer frame and grid expected")
    left, top, width, height = frames[1]
    result = set()
    for (x, y, a, b), colour in shapes:
        if colour is None:
            continue
        check(colour in ("000000", "FFFFFF"), "unexpected drawing fill")
        cols = [i for i in range(w) if x <= left + (i+.5)*width/w < x+a]
        rows = [j for j in range(h) if y <= top + (j+.5)*height/h < y+b]
        paint = result.add if colour == "000000" else result.discard
        for i in cols:
            for j in rows:
                paint((i, j))
    return result


def main():
    if not all(p.is_file() for p in (H1, TT1, K / "t88.zip")):
        print("SKIP missing corpus. Fetch groups jbig2dec and t88-annex-k.")
        return
    for tool in ("pdftotext", "pdftoppm", "lake"):
        if not shutil.which(tool):
            print("SKIP missing", tool)
            return
    run(sys.executable, "-I", "scripts/fetch-corpus.py", "--check",
        "--group", "jbig2dec", "--group", "t88-annex-k")
    package = (K / "t88.zip").read_bytes()
    check(hashlib.sha256(package).hexdigest() ==
          "e2a3c458c4d28d5a835c0815fd9b23e197dbc1b83fe81d8e8d8b2ac413d8f22f", "ITU ZIP")
    with ZipFile(io.BytesIO(package)) as archive:
        pdf = archive.read("ITU-T_T_88__08_2018.pdf")
        with ZipFile(io.BytesIO(archive.read("ITU-T_T_88__08_2018.docx"))) as doc:
            document = ElementTree.fromstring(doc.read("word/document.xml"))
    h1 = listing(pdf)
    tt1 = TT1.read_bytes()
    delta = [(i, a, b) for i, (a, b) in enumerate(zip(h1, tt1)) if a != b]
    print("H.1", len(h1), "bytes, (offset, H.1, TT1) decimal", delta)
    check(len(tt1) == len(h1) and delta == [(155, 1, 17), (156, 16, 0)], "TT1 changes")
    trace(h1, False)
    trace(tt1, True)
    refs = [bmp(f"{TT1.stem}_TT0{i}.bmp", w, h) for i, (w, h) in enumerate(SIZES)]
    compare("Original BMPs", [bmp(f"codeStreamTest{n}.bmp", *size)
                              for n, size in zip((1, 1, 2), SIZES)], refs)
    first = rendered(pdf, "143", 64, 56, 170, 286, 849, 734)
    third = rendered(pdf, "149", 37, 8, 332, 549, 526, 114)
    compare("PDF H.1/H.5", [first, first, third], refs)
    first = drawing(document, "Figure H.1 –", 64, 56)
    third = drawing(document, "Figure H.5 –", 37, 8)
    compare("DOCX H.1/H.5", [first, first, third], refs)
    lean = ["lake", "env", "lean", "--run", "Tests/PageDump.lean"]
    with tempfile.TemporaryDirectory() as tmp:
        prefix = Path(tmp) / "page"
        run(*lean, H1, prefix)
        pages = sorted(prefix.parent.glob("page-*.pbm"))
        compare("Lean H.1", pbms(b"".join(p.read_bytes() for p in pages)), refs)
    result = subprocess.run([*lean, "--hash", TT1], cwd=ROOT, capture_output=True, text=True)
    print("Lean TT1", result.stderr.strip())
    check(result.returncode == 1 and result.stderr.strip().endswith(
        "JBIG2.ErrorKind.truncated stage JBIG2.Stage.text offset 179 a 2 b 0"), "TT1 diagnosis")
    if shutil.which("jbig2dec") and run("jbig2dec", "--version").strip() == b"jbig2dec 0.20":
        for path in (H1, TT1):
            data = run("jbig2dec", "-t", "pbm", "-o", "-", path)
            compare("jbig2dec " + path.name, pbms(data), refs, (74 if path == TT1 else 0, 0, 0))
    else:
        print("SKIP optional jbig2dec 0.20 comparison")


if __name__ == "__main__":
    main()
