# Segment dump: format, independent walker, differential check (M1)

Phase 1's milestone M1 asks that every corpus stream parse to a segment list identical to an
independent walker's. Two programs print the same JSON-lines dump of a stream's segments:

* `lake exe segment-dump` (task 1.8a, `Tests/SegmentDump.lean`), which runs the Lean parser
  (`JBIG2/File.lean`, `JBIG2/Segment.lean`);
* `scripts/walk-segments.py` (task 1.8b), a stdlib Python walker written from T.88 as
  described by secondary sources, **without reading the Lean parser** (design and sources
  below).

`scripts/diff-segments.py` runs both on every corpus stream and reports differences.

## 1. Format (the reference; both programs follow it byte for byte)

UTF-8 JSON lines on stdout, keys in exactly this order, no spaces after `:` or `,` (Python:
`json.dumps(obj, separators=(",", ":"))` with dicts built in this key order; Lean: build the
strings by hand).

Line 1 (file):

    {"kind":"file","org":"sequential"|"random"|"embedded","ext":true|false,"pages":<n>|null}

* `org`: file organisation; for `--embedded` input it is `"embedded"`, `ext` false, `pages`
  null.
* `ext`: the file header's extended-template flag; `pages`: the declared page count, or null
  when unknown.

Then one line per segment, in stream order (globals stream first in embedded mode):

    {"kind":"seg","src":"main"|"globals","num":<n>,"type":<n>,"page":<n>,"refs":[<n>,...],"retain":[0|1,...],"dnr":true|false,"hdr":<offset>,"data":<offset>,"len":<n>,"unknown":true|false}

* `num` segment number; `type` the raw type code (0–63); `page` page association (number as
  stored); `refs` referred-to segment numbers in header order; `retain` the retention bits as
  stored, least significant bit first, all bits of the retention field (short form: 5 bits;
  long form: 8×⌈(count+1)/8⌉ bits); `dnr` flags bit 7 (deferred non-retain).
* `hdr` byte offset of the segment header in its buffer; `data` byte offset of the data;
  `len` the data length actually used (for an unknown-length region: the computed length
  incl. end marker and row count); `unknown` true iff the header declared `0xFFFFFFFF`.

Last line:

    {"kind":"end","segments":<n>,"trailing":<n>}

(`segments` = number of `seg` lines, globals included; `trailing` = bytes after an
end-of-file segment in the main buffer.)

On a parse error nothing else is printed: exactly one line `{"kind":"error"}` and exit
status 1 (Lean: any `Error`; Python: any parse failure). Exit 0 otherwise.

The Lean exe may print a final extra line `{"kind":"valid","ok":true|false}` only with the
flag `--validate`; the diff never passes that flag.

The walker has one extra mode, `--types`, printing the sorted set of segment type codes of
the stream (globals included) as one line, e.g. `{"kind":"types","types":[0,7,16,23,39,48,49,51]}`
(or `{"kind":"error"}`, exit 1). Later phases use it to pick the streams of their
differential tests.

## 2. Running it

From the repository root, after `python3 -I scripts/fetch-corpus.py` and
`python3 -I scripts/extract-pdf-jbig2.py` (the PDF streams):

    python3 -I scripts/walk-segments.py FILE                          # file with header
    python3 -I scripts/walk-segments.py --embedded STREAM [GLOBALS]   # PDF-style stream
    python3 -I scripts/walk-segments.py --types [--embedded] ...      # type set
    python3 -I scripts/walk-segments.py --debug ...                   # error reason on stderr

    python3 -I scripts/diff-segments.py                 # walker vs `lake exe segment-dump`
    python3 -I scripts/diff-segments.py --lean-cmd CMD  # any other dump command
    python3 -I scripts/diff-segments.py --walker-only   # walker alone; lists its errors
    python3 -I scripts/diff-segments.py -v              # also list streams both reject

The stream set: every `.jb2`/`.jbig2` under
`corpus/files/{jbig2dec,artifex-tests,serenity,hayro-jbig2}` (found on disk, so the T.89
streams extracted from `t89-halftone.zip` are included) and, from the `pdf_jbig2` group of
`corpus/manifest.json`, every extracted image stream (`jbig2_extract.images[].stream.path`,
with `globals.path` when `globals` is not null) plus the group's `embedded-stream` entries
(pdfbox-jbig2 `21.jb2` with `21.glob`) — 539 streams at the time of writing. Both programs
get the same arguments (`FILE` or `--embedded STREAM [GLOBALS]`) and run from the repository
root.

The diff prints one line per problem — `DIFFER <file>: line <k>` with both lines, or
`ONE ERRORS (<side>) <file>` — then the counts
`<n> streams: <a> identical, <b> differ, <c> both error, <d> one errors`. A stream is
"identical" when both exit 0 with the same lines, "both error" when both print exactly
`{"kind":"error"}` with exit 1. Exit status 1 when anything differs or exactly one side
errors, else 0. Manifest roles (`lenient`, `malformed`, …) are shown next to the file.

Walker results on the corpus (2026-12-16): 539 streams, 534 parsed (2927 segments), 5
errors — hayro's `lenient_trailing_bytes` (2 stray bytes after the last segment, no
end-of-file segment), `lenient_truncated_segment` (data length past the end),
`lenient_unknown_length_intermediate` (unknown length on type 36), and the two known-bad
PDF streams `jbig2_file_header` (stream starts with a file header) and `bug_867501`
(truncated by a wrong `/Length`). The walker's type lists agree with the `segment_types`
recorded in the manifest for 157 of the 160 extracted PDF streams; the other three are
exactly the unknown-length marker and the two bad streams above.

## 3. Walker design

One file, stdlib only, no state beyond the input buffers. Every check raises `ParseError`,
which becomes `{"kind":"error"}`.

* **File header (D.4).** 8-byte ID `97 4A 42 32 0D 0A 1A 0A`; flags byte: bit 0 set =
  sequential, clear = random access; bit 1 = page count unknown (no 4-byte count follows);
  bit 2 = extended templates (`ext`); bit 3 = coloured regions (parsed, not reported); bits
  4–7 reserved → error (as hayro; jbig2dec only warns). Then the 4-byte big-endian page count
  unless bit 1.
* **Organisations (D.1–D.3).** Sequential: header, data, header, data … Random access: all
  segment headers up to and including the end-of-file segment (or to the end of the
  buffer), then the data parts in the same order. Embedded: no file header; the globals
  stream (if any) is walked sequentially first (`src` = `globals`), then the main stream.
  Every walk stops after an end-of-file segment (type 51); the bytes after it in the main
  buffer are `trailing` (in the globals they are ignored). A walk without an end-of-file
  segment stops cleanly at the exact end of the buffer.
* **Segment header (7.2).** 4-byte number; flags byte: bits 0–5 type, bit 6 page
  association is 4 bytes, bit 7 `dnr`; referred-to count: top 3 bits of the next byte are
  the short count 0–4 with the low 5 bits as retention bits, 7 = long form (29-bit count in
  that byte and the next three, then ⌈(count+1)/8⌉ retention bytes), 5 or 6 → error.
  Retention bits LSB first, all of them. Referred-to numbers are 1 byte when the segment's
  own number ≤ 256, 2 when ≤ 65536, else 4. Page association 1 or 4 bytes; data length 4
  bytes. `0xFFFFFFFF` (unknown) is accepted only on type 38 (immediate generic region;
  7.2.7), as hayro in strict mode. Reserved type codes, references to later segments and
  page rules are **not** checked here: they belong to structure validation (1.6).
* **Unknown length (7.2.7, the immediate generic region).** At the data start, require 18
  bytes; generic region flags at data offset 17 (after the 17-byte region information):
  MMR = bit 0, GBTEMPLATE = bits 1–2, EXTTEMPLATE = bit 4. Skip the AT bytes (0 with MMR, 24
  for template 0 with EXTTEMPLATE, 8 for template 0, else 2), because the end marker may
  occur inside them (hayro's `generic_unknown_length_custom_at`). Scan byte by byte for
  `00 00` (MMR) or `FF AC` (arithmetic) at a position `q` with `q + 6 ≤ end of buffer`; the
  length is `q + 6 − data start` (marker and the 4-byte row count included). No match →
  error.
* **Truncation.** Any field or data part that runs past the end of its buffer is an error
  (hayro's lenient mode would stop there instead).

Choices made where the sources differ (re-check against the T.88 text when available,
`docs/standard.md` §7): reserved file-header bits are an error (hayro) rather than a warning
(jbig2dec); the extended AT field is 24 bytes (hayro); the long-form retention field is
⌈(count+1)/8⌉ bytes (hayro; jbig2dec's `(count+1)/8` rounds down).

## 4. Sources

Read via `gh api` at the commits pinned in `docs/standard.md` §1.2, nothing copied:

* jbig2dec `27817ffbb6aa4ba9d3ef4601538c1f83a74de5b9`: `jbig2_segment.c`
  (`jbig2_parse_segment_header`: 7.2.2–7.2.7), `jbig2.c` (`jbig2_data_in`: file header D.4,
  sequential/random-access states, embedded mode, the unknown-length scan for type 38);
  `jbig2_generic.c` fetched but not needed.
* hayro-jbig2 (repository `LaurenzV/hayro`, directory `hayro-jbig2/`)
  `82b252bc7431a7ba9e196620ae2a278d33e8905d`: `src/file.rs` (file header, organisations),
  `src/segment.rs` (header parsing, strict checks, `scan_for_immediate_generic_region_size`,
  and two header examples whose decoded values the walker reproduces).
* `docs/standard.md` (clause map, segment types) and the ledger's Gotchas.

Not read, to keep the walker independent: every `.lean` file of this repository and
`scripts/decode-ref.py` (which contains another annex-D walker).
