"""Check the pinned hayro strict references using page-dump (Plan §§7–8).

Only the four manifest-verified 1-bit PNGs are supported here. Their
scanlines all use filter 0. No image library is needed by the decoder.
"""
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import tempfile
import zlib

ROOT = Path(__file__).resolve().parents[1]
FILES = ROOT / "corpus/files"


def raster(data, width, height, invert=False):
    stride = (width + 7) // 8
    if len(data) != height * stride:
        raise ValueError("bad packed raster length")
    return [bytes(((data[y * stride + x // 8] >> (7 - x % 8)) & 1) ^ invert
                  for x in range(width)) for y in range(height)]


def reference(data):
    if not data.startswith(b"\x89PNG\r\n\x1a\n"):
        raise ValueError("missing PNG signature")
    pos = 8
    parts = {}
    while pos < len(data):
        size, tag = struct.unpack_from(">I4s", data, pos)
        parts.setdefault(tag, []).append(data[pos + 8:pos + 8 + size])
        pos += 12 + size
    width, height, depth, kind, comp, filt, interlace = struct.unpack(">IIBBBBB", parts[b"IHDR"][0])
    if (depth, comp, filt, interlace) != (1, 0, 0, 0) or kind not in (0, 3):
        raise ValueError("unexpected PNG format")
    if kind == 3 and parts[b"PLTE"] != [bytes.fromhex("ffffff000000")]:
        raise ValueError("unexpected palette")
    stride = 1 + (width + 7) // 8
    rows = zlib.decompress(b"".join(parts[b"IDAT"]))
    if len(rows) != stride * height or any(rows[::stride]):
        raise ValueError("unexpected PNG size or filter")
    raw = b"".join(rows[i + 1:i + stride] for i in range(0, len(rows), stride))
    return raster(raw, width, height, kind == 0)


def main():
    manifest = json.loads((ROOT / "corpus/manifest.json").read_bytes())
    group = manifest["groups"]["hayro-jbig2"]["files"]
    cases = [f for f in group if f.get("hayro", {}).get("mode") == "strict"]
    refs = {}
    for entry in group:
        path = entry["path"]
        if not path.endswith(".png") and entry not in cases:
            continue
        data = (FILES / path).read_bytes()
        if hashlib.sha256(data).hexdigest() != entry["sha256"]:
            raise ValueError(f"bad hash for {path}")
        if path.endswith(".png"):
            refs[path] = reference(data)
    checked = 0
    if len(cases) != 159 or len(refs) != 4:
        raise ValueError("unexpected strict corpus inventory")
    for entry in cases:
        settings = entry["hayro"]
        path = FILES / entry["path"]
        expected = settings["references"]
        with tempfile.TemporaryDirectory() as tmp:
            subprocess.run([ROOT / ".lake/build/bin/page-dump", path, Path(tmp) / "out"],
                           check=True, stdout=subprocess.DEVNULL)
            if len(list(Path(tmp).glob("*.pbm"))) != len(expected):
                raise ValueError(f"wrong page count for {path}")
            for n, name in enumerate(expected, 1):
                page = (Path(tmp) / f"out-{n}.pbm").read_bytes()
                magic, dims, raw = page.split(b"\n", 2)
                w, h = map(int, dims.split())
                want = refs[name]
                if "crop" in settings:
                    x, y, dx, dy = settings["crop"]
                    want = [row[x:x + dx] for row in want[y:y + dy]]
                if magic != b"P4" or raster(raw, w, h) != want:
                    raise ValueError(f"pixel mismatch in {path}, page {n}")
                checked += 1
    print(f"hayro: {len(cases)} strict streams, {checked} pages matched the four PNG references")


if __name__ == "__main__":
    main()
