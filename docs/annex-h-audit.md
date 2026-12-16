# Annex H.1 and the Annex K TT1 stream

**H.1 passes and TT1 fails in the first text region.** The H.1 byte listing decodes to the three
published TT1 images. The TT1 attachment changes two bytes in the symbol ID table,
then supplies too few bits for the declared five symbol instances. Both
presets reject TT1. The H.1 stream supplies the positive comparisons.

## Which bytes to use

Both Annex H and Annex K identify themselves as informative in the
[2018 recommendation](standard.md#11-verified-downloads). Neither example
defines the decoding rules. Apply clauses 7.4.3.1.7, 6.4.5–10 and Annex B to
each file as supplied. For reproducing H.1 use the printed stream on pages
129–130. Its 860 bytes exactly match the corpus copy from jbig2dec. For
Table K.1 row 1 use the unmodified electronic attachment.

| File | SHA-256 |
|---|---|
| `jbig2dec/annex-h.jbig2` | `72f995d9ca340913d0558ce49ea61226c6c6e423b28a63111d537455e944fdcb` |
| `t88-annex-k/codeStreamTest1_TT1.jb2` | `d7fed4f97e960c45c404eb94dac84cfcd1dbb77f774aa3c58c052783c130b543` |

## Where the results diverge

All offsets below are zero-based. Segment 3 is the first page's immediate
lossless text region. Its 49 data bytes occupy `[130, 179)`. The count at 151
is five. The segment refers to dictionaries 0 and 2 supplying three symbols.
The **only** changed bytes are at 155–156 (`009B–009C`), the first four
nibbles of the 35 RUNCODE prefix lengths. All remaining lengths are zero.

| Stream | Bytes | RUNCODE for bits 0 and 1 | ID lengths from bits 110 | ID codes in symbol order |
|---|---|---|---|---|
| H.1 | `01 10` | 1, 2 | 2, 2, 1 | `10`, `11`, `0` |
| TT1 | `11 00` | 0, 1 | 1, 1, 0 | `0`, `1`, unused |

These assignments follow B.3 and the RUNCODE meanings in Table 32
(pp. 63–64). The [Huffman audit](audit/huff.md#segment-and-caller-checks)
explains the stray references to Table 29 in the prose. A zero
length excludes a symbol. Thus TT1 can never select ID 2, used twice by H.1.
One padding bit follows the three run codes. Both text payloads then start
at byte 173 with the same 48 bits. The initial DT, next DT and first S
consume 12 bits in total (Tables B.12 and B.6). Each row below includes the
two CURT bits, the ID and the following delta S (IDS, Table B.8). Bit counts
are cumulative from byte 173.

| Instance | H.1 CURT / ID / IDS | Bits | TT1 CURT / ID / IDS | Bits |
|---|---|---:|---|---:|
| 1 | 1 / 1 / 0 | 19 | 1 / 1 / 6 | 22 |
| 2 | 1 / 2 / 0 | 25 | 0 / 0 / 142 | 37 |
| 3 | 3 / 0 / 0 | 32 | 0 / 1 / 2 | 45 |
| 4 | 1 / 2 / 0 | 38 | 0 / 0 / missing | 48 |
| 5 | 1 / 1 / OOB | 44 | unreachable | — |

TT1 consumes one bit for the first ID where H.1 consumes two. That leaves
`100` followed by `0010` for the first IDS, or 4 + 2. The fourth ID exhausts
the segment. Even the shortest IDS prefix requires two more bits. Byte 179
belongs to the next segment. The strict result is `truncated` at stage
`text`, offset 179, requested 2, available 0. H.1 ends the strip with OOB
and skips four padding bits. The evidence establishes the effect of the
two changes. It does not identify how the attachment acquired them.

## Pixel evidence

The comparison uses the three reconstructed BMPs in Table K.1 order
(`_TT00`, `_TT01`, `_TT02`). Pages 1 and 2 are 64×56 and correspond to
Figure H.1. Page 3 is 37×8 and corresponds to Figure H.5, as described at
the end of H.1. Only visible pixels count.

| Compared with the reconstructed BMPs | Page 1 differences | Page 2 | Page 3 |
|---|---:|---:|---:|
| Original BMPs listed in Table K.1 | 0 | 0 | 0 |
| PDF figure grids | 0 | 0 | 0 |
| DOCX figure grids | 0 | 0 | 0 |
| Strict Lean decoder on H.1 | 0 | 0 | 0 |
| jbig2dec 0.20 on H.1 | 0 | 0 | 0 |
| jbig2dec 0.20 on TT1 | 74 | 0 | 0 |

jbig2dec warns of six instances in segment 3 on TT1. Its output disagrees
with the published first page. The strict decoder returns an error for the
whole attachment, so it contributes no TT1 page matches.

The figures are vector drawings. The script samples the centre of every cell
in two independent representations. It renders PDF pages 143 and 149
(printed pages 131 and 137) at 144 dpi using Poppler. The measured grid
bounds in the script include the outer rules. It also reads the DOCX
DrawingML rectangles in paint order, applying the nested group transform
in Figure H.1 and ignoring grid lines. The DOCX path avoids any dependency
on PDF antialiasing. The script reads both documents in memory from the
verified ZIP and never runs bundled software.

## Reproduce

From the repository root with Python 3.9+, the pinned Lean toolchain and
Poppler's `pdftotext` and `pdftoppm` available, run

```sh
python3 -I scripts/fetch-corpus.py --group jbig2dec --group t88-annex-k
lake build tests
python3 -I scripts/check-annex-h.py
```

The script checks the corpus hashes, extracts the hexadecimal listing,
traces the two text payloads and invokes `Tests/PageDump.lean` in strict
mode. It checks the jbig2dec results only with version 0.20. A missing
corpus or tool produces a skip message. A discrepancy exits with an error.

## Verification at `6667854`

On 2026-12-16 `python3 -I scripts/check-annex-h.py` reproduced the
two changed bytes and both traces above. There were zero differences
on every page in the original BMP, PDF, DOCX, Lean H.1 and jbig2dec
H.1 comparisons. jbig2dec 0.20 reported six instances for TT1 and
differed by 74, 0 and 0 pixels. No check was skipped.

The [two-preset replay](annex-k-audit.md#replaying-the-refusals)
also returned `truncated text 179 2 0` for TT1 with the specification
and production decoder under both presets. The [full corpus run](deviations-from-spec.md#6-reproduction-and-results)
checks H.1 through [Tests/AnnexH](../Tests/AnnexH.lean) for document
hash, page-by-page agreement with jbig2dec and image relationships.
[Tests/AnnexK](../Tests/AnnexK.lean) separately checks the three H.1
pages against the TT1 reconstruction BMPs. For the distinct H.2
arithmetic test sequence see the [MQ trace](audit/mq.md#reproducing-the-trace).
