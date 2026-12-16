#!/usr/bin/env python3
"""Independent JBIG2 segment walker (task 1.8b).

Written from T.88 as described by secondary sources (jbig2dec `jbig2.c` and
`jbig2_segment.c`, hayro-jbig2 `file.rs` and `segment.rs`, `docs/standard.md`), without
reading the Lean parser. It prints the segment list of one stream in the JSON-lines
format of `docs/segment-dump.md`, which `lake exe segment-dump` prints too;
`scripts/diff-segments.py` compares the two.

Usage (stdlib only, run with `python3 -I`):
    walk-segments.py [--types] FILE                    file with a file header (Annex D.1/D.2)
    walk-segments.py [--types] --embedded STREAM [GLOBALS]
                                                       embedded stream (Annex D.3), globals first
`--types` prints the sorted set of segment type codes instead of the dump:
    {"kind":"types","types":[0,38,48,49,51]}
Any parse failure prints exactly {"kind":"error"} and exits 1; with --debug the reason
goes to stderr. Exit 2 for a usage error.
"""

import json
import sys

FILE_ID = bytes([0x97, 0x4A, 0x42, 0x32, 0x0D, 0x0A, 0x1A, 0x0A])  # D.4.1
TYPE_END_OF_FILE = 51
TYPE_IMMEDIATE_GENERIC = 38
UNKNOWN_LENGTH = 0xFFFFFFFF


class ParseError(Exception):
    pass


def need(buf, pos, n, what):
    if n < 0 or pos + n > len(buf):
        raise ParseError(f"truncated {what} at {pos}: need {n}, have {len(buf) - pos}")


def be(buf, pos, n):
    return int.from_bytes(buf[pos:pos + n], "big")


def parse_file_header(buf):
    """D.4: ID string, flags byte, optional 4-byte page count. Returns (dict, next pos)."""
    need(buf, 0, 9, "file header")
    if buf[:8] != FILE_ID:
        raise ParseError("bad file ID string")
    flags = buf[8]
    if flags & 0xF0:
        raise ParseError(f"reserved file header flag bits set: {flags:#04x}")
    sequential = bool(flags & 0x01)       # bit 0: 1 = sequential, 0 = random access
    unknown_pages = bool(flags & 0x02)    # bit 1: number of pages unknown
    ext = bool(flags & 0x04)              # bit 2: extended templates (Amd 2)
    # bit 3 (0x08): coloured region segments (Amd 3) -- parsed, not reported
    pos = 9
    pages = None
    if not unknown_pages:
        need(buf, pos, 4, "page count")
        pages = be(buf, pos, 4)
        pos += 4
    return {"org": "sequential" if sequential else "random", "ext": ext,
            "pages": pages}, pos


def parse_segment_header(buf, pos):
    """7.2: one segment header starting at pos. Returns (dict, position after it)."""
    start = pos
    need(buf, pos, 6, "segment header")
    num = be(buf, pos, 4)                         # 7.2.2
    flags = buf[pos + 4]                          # 7.2.3
    seg_type = flags & 0x3F
    page_long = bool(flags & 0x40)
    dnr = bool(flags & 0x80)
    pos += 5
    first = buf[pos]                              # 7.2.4
    short_count = first >> 5
    if short_count in (5, 6):
        raise ParseError(f"referred-to count field {short_count} is invalid")
    if short_count == 7:                          # long form
        need(buf, pos, 4, "long referred-to count")
        count = be(buf, pos, 4) & 0x1FFFFFFF
        pos += 4
        nbytes = (count + 1 + 7) // 8
        need(buf, pos, nbytes, "retention bytes")
        retain = []
        for b in buf[pos:pos + nbytes]:
            retain.extend((b >> i) & 1 for i in range(8))  # LSB first
        pos += nbytes
    else:                                         # short form: 5 retention bits
        count = short_count
        retain = [(first >> i) & 1 for i in range(5)]
        pos += 1
    width = 1 if num <= 256 else (2 if num <= 65536 else 4)  # 7.2.5
    need(buf, pos, count * width, "referred-to segment numbers")
    refs = [be(buf, pos + i * width, width) for i in range(count)]
    pos += count * width
    pwidth = 4 if page_long else 1                # 7.2.6
    need(buf, pos, pwidth, "page association")
    page = be(buf, pos, pwidth)
    pos += pwidth
    need(buf, pos, 4, "data length")              # 7.2.7
    length = be(buf, pos, 4)
    pos += 4
    unknown = length == UNKNOWN_LENGTH
    if unknown and seg_type != TYPE_IMMEDIATE_GENERIC:
        raise ParseError(f"unknown data length on segment type {seg_type}")
    return {"num": num, "type": seg_type, "page": page, "refs": refs,
            "retain": retain, "dnr": dnr, "hdr": start,
            "len": None if unknown else length, "unknown": unknown}, pos


def unknown_length(buf, data):
    """7.2.7 / 7.4.6.4: length of an immediate generic region of unknown length whose
    data starts at `data`: the 17-byte region information, the flags byte, the AT bytes,
    the coded data, the 2-byte end sequence and the 4-byte row count."""
    need(buf, data, 18, "generic region header")
    gflags = buf[data + 17]
    mmr = bool(gflags & 0x01)
    template = (gflags >> 1) & 0x03
    ext = bool(gflags & 0x10)
    if mmr:
        at = 0
    elif template == 0:
        at = 24 if ext else 8
    else:
        at = 2
    q = data + 18 + at
    need(buf, data + 18, at, "AT flags")
    marker = b"\x00\x00" if mmr else b"\xFF\xAC"
    while q + 6 <= len(buf):
        if buf[q:q + 2] == marker:
            return q + 6 - data
        q += 1
    raise ParseError(f"no end sequence for unknown-length region at {data}")


def assign_data(buf, seg, pos):
    seg["data"] = pos
    if seg["unknown"]:
        seg["len"] = unknown_length(buf, pos)
    need(buf, pos, seg["len"], f"data of segment {seg['num']}")
    return pos + seg["len"]


def walk_sequential(buf, pos, src):
    """D.1 (and D.3): header, data, header, data, ... until an end-of-file segment or
    the end of the buffer. Returns (segments, trailing bytes after end of file)."""
    segs = []
    while pos < len(buf):
        seg, pos = parse_segment_header(buf, pos)
        pos = assign_data(buf, seg, pos)
        seg["src"] = src
        segs.append(seg)
        if seg["type"] == TYPE_END_OF_FILE:
            return segs, len(buf) - pos
    return segs, 0


def walk_random(buf, pos):
    """D.2: all segment headers (up to and including end of file, or to the end of the
    buffer), then the data parts in the same order."""
    segs = []
    eof = False
    while pos < len(buf):
        seg, pos = parse_segment_header(buf, pos)
        seg["src"] = "main"
        segs.append(seg)
        if seg["type"] == TYPE_END_OF_FILE:
            eof = True
            break
    for seg in segs:
        pos = assign_data(buf, seg, pos)
    return segs, (len(buf) - pos) if eof else 0


def walk(main, globals_=None, embedded=False):
    if embedded:
        head = {"org": "embedded", "ext": False, "pages": None}
        segs = []
        if globals_ is not None:
            # Trailing bytes after an end-of-file segment in the globals are not reported.
            segs, _ = walk_sequential(globals_, 0, "globals")
        msegs, trailing = walk_sequential(main, 0, "main")
        segs += msegs
    else:
        head, pos = parse_file_header(main)
        if head["org"] == "sequential":
            segs, trailing = walk_sequential(main, pos, "main")
        else:
            segs, trailing = walk_random(main, pos)
    return head, segs, trailing


def dump_lines(head, segs, trailing):
    d = lambda o: json.dumps(o, separators=(",", ":"))
    out = [d({"kind": "file", "org": head["org"], "ext": head["ext"],
              "pages": head["pages"]})]
    for s in segs:
        out.append(d({"kind": "seg", "src": s["src"], "num": s["num"], "type": s["type"],
                      "page": s["page"], "refs": s["refs"], "retain": s["retain"],
                      "dnr": s["dnr"], "hdr": s["hdr"], "data": s["data"],
                      "len": s["len"], "unknown": s["unknown"]}))
    out.append(d({"kind": "end", "segments": len(segs), "trailing": trailing}))
    return out


USAGE = ("usage: walk-segments.py [--types] [--debug] FILE\n"
         "       walk-segments.py [--types] [--debug] --embedded STREAM [GLOBALS]\n")


def main(argv):
    types = "--types" in argv
    debug = "--debug" in argv
    embedded = "--embedded" in argv
    rest = [a for a in argv if a not in ("--types", "--debug", "--embedded")]
    if any(a.startswith("--") for a in rest) or not rest or len(rest) > (2 if embedded else 1):
        sys.stderr.write(USAGE)
        return 2
    try:
        with open(rest[0], "rb") as f:
            main_buf = f.read()
        glob_buf = None
        if len(rest) == 2:
            with open(rest[1], "rb") as f:
                glob_buf = f.read()
    except OSError as e:
        sys.stderr.write(f"walk-segments: {e}\n")
        return 2
    try:
        head, segs, trailing = walk(main_buf, glob_buf, embedded)
    except ParseError as e:
        if debug:
            sys.stderr.write(f"walk-segments: {e}\n")
        print(json.dumps({"kind": "error"}, separators=(",", ":")))
        return 1
    if types:
        print(json.dumps({"kind": "types", "types": sorted({s["type"] for s in segs})},
                         separators=(",", ":")))
    else:
        sys.stdout.write("\n".join(dump_lines(head, segs, trailing)) + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
