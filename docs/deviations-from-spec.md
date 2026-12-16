# Stream deviations and reader disagreements

Section 1 lists published test streams that do not conform to T.88. For each one it records
what the stream does, which clause it breaks, what other decoders do with it, and what a
decoder would have to accept to produce the published reference image. The strict decoder
(`JBIG2.decodeFile` with the default options) refuses every stream in §1. It refuses
them on purpose, and the test suite checks the exact refusal (`Tests/AnnexH.lean`,
`refDeviations`). The project also rejects both streams in lenient mode.
Support for this draft encoding is unplanned unless a human explicitly requests it.

Clause numbers are those of T.88 (08/2018), as quoted by SerenityOS (`docs/standard.md` §1).
The 2018 text is now available. The analysis in §1 relies on those quotations
(tags [S], [J], [H] of `docs/standard.md` §1.2).

## 1. `042_13.jb2` and `042_14.jb2`: one-instance refinement coded as a text region

**Streams.** `artifex-tests/jbig2/042_13.jb2` (arithmetic) and `042_14.jb2` (Huffman) are
from the UBC "Power JBIG2" suite. Copies of them are embedded in the PDFs under
`artifex-tests/pdf/Jbig2_042_13/` and `Jbig2_042_14/`. The suite's `index.html` dates both
streams **21 March 1999** ("Symbol Region, Ref-Agg", `sr:refdict`, and the Huffman variant
`sr:huff:refdict`). That is before T.88 was approved (02/2000). The published reference image
is `042.bmp` (1728×2339), the same image as the other `042_*` streams.

**Structure** (`scripts/walk-segments.py`). Both streams have seven segments:

| # | Type | What it is |
|---|---|---|
| 0 | 62 | extension (the encoder's comment) |
| 1 | 48 | page information |
| 2 | 0 | symbol dictionary, SDREFAGG = 0, 468 new symbols, all exported |
| 3 | 0 | symbol dictionary referring to segment 2: SDREFAGG = 1, SDRTEMPLATE = 0, GRAT = (−1, −1, −1, −1), 1972 new symbols, 2440 exported |
| 4 | 7 | immediate lossless text region referring to segment 3 |
| 5 | 49 | end of page |
| 6 | 51 | end of file |

In `042_13`, segment 3 has flags 0x0002 (SDHUFF = 0, SDTEMPLATE = 0). The segment data start at byte
5811 and the coded symbols start at 5833. In `042_14`, segment 3 has flags 0x0003 (SDHUFF = 1, standard tables B.4, B.2, B.1, B.1).
The segment data start at byte 7715 and the coded symbols start at 7729.

**What T.88 requires** (6.5.8.2, [checked against the 2018 edition](audit/symbol.md)). After REFAGGNINST is decoded:

* if REFAGGNINST > 1, the bitmap is a text region, with the parameters of Table 17
  (6.5.8.2 step 2);
* if REFAGGNINST = 1, the bitmap is decoded by **6.5.8.2.2** (step 3). The decoder reads the
  symbol ID (IAID, or SBSYMCODELEN raw bits under Huffman), then RDX and RDY (IARDX and IARDY,
  or Table B.15). Under Huffman it then reads BMSIZE (B.1) and byte-aligns. Finally it runs
  one generic refinement with the parameters of Table 18.

**What the streams contain.** Their encoder codes **every** refinement or aggregate symbol as
a text region with the parameters of Table 17, the one-instance case included: a symbol with
REFAGGNINST = 1 is a one-instance text region. That region carries strip T, first S, the
symbol ID, the refinement flag RI and, for a refined instance, RDW, RDH, RDX and RDY. Under
Huffman it also carries RSIZE and the refinement data. The 6.5.8.2.2 procedure reads none of
these fields. The streams therefore break **6.5.8.2 step 3 / 6.5.8.2.2**. They are not
conforming T.88 bitstreams. Most likely they follow a draft from before T.88 was approved,
written before the REFAGGNINST = 1 shortcut existed. That cause is an inference from the date
and the evidence below. No draft text has been obtained.

**Evidence.**

1. *Strict reading (ours, and that of all three reference decoders).*
   * `042_13`: the first symbol of segment 3 decodes HCDH, DW and REFAGGNINST = 1, then the
     ID, which nico's notes give as 286. IARDX then decodes **OOB**. That is a value
     6.5.8.2.2 cannot accept. Our error is
     `malformed stage symbolDict offset 5837 a 11 b 1` (IARDX, OOB where a value is
     required), 4 bytes into the data.
   * `042_14`: by 6.5.8.2.2 the first symbol is HCDH = 1, DW = 1, REFAGGNINST = 1, ID = 0,
     RDX = 0, RDY = 0 and BMSIZE = 0. The second symbol then reads REFAGGNINST = 24 out of the
     next fields. Its 24-instance text region finds no matching Huffman code at byte 7735, and
     our error is `malformed stage huffman offset 7735 a 0 b 0`. The trace was made by hand
     with the standard tables (scratch script, not kept). Our decoder fails at the same
     byte.
2. *Draft reading.* We changed one line of `JBIG2/SymbolDict.lean` (`symbolBitmap`) so that
   REFAGGNINST = 1 takes the same path as REFAGGNINST > 1: `aggParams` with SBNUMINSTANCES = 1,
   that is Table 17 with SBSYMCODELEN = ⌈log₂(SDNUMINSYMS + SDNUMNEWSYMS)⌉ and the contexts
   shared across the dictionary. Nothing else was changed. With that change **both streams
   decode, and their page equals `042.bmp` with 0 differing pixels** (371 671 black pixels in
   each). The comparison read the BMP as `Tests/AnnexH.lean` does. This experiment was not
   committed.
3. *The draft reading breaks conforming streams.* The same modified decoder was run on all
   379 `.jb2`/`.jbig2` files in `corpus/files`. Only 33 files gave a different result.
   Two are `042_13` and `042_14`, which now decode. The other **31 files (30 distinct
   streams) stop decoding**: 20 hayro `symbol_*refine*`/`*aggregate*` streams, 9 SerenityOS
   `bitmap-symbol-*refine*`/`*refagg*` streams (each of which decodes to `bitmap.bmp` under
   the strict reading), and **`annex-h.jbig2`, the example bitstream of T.88 Annex H itself**.
   `annex-h.jbig2` is counted twice in the 31, once under `jbig2dec/` and once under
   `serenity/`. So the published standard means the 6.5.8.2.2 reading, and the two readings
   exclude each other: no single decoder setting serves both groups.

**What other decoders do.**

| Decoder | Result | Source |
|---|---|---|
| jbig2dec 0.20 | stops at the same point and emits a white page; its own tests mark both streams `known_WHITE_PAGE_DECODED` | `test_jbig2dec.py`; the FreeBSD port's `KNOWN_BAD_JB2S` also lists both |
| SerenityOS @5ed64982 and current master @0add8d93 | refuses: `decode_non_oob` on IARDX ("Unexpected OOB") for 042_13; 042_14 is read by the same 6.5.8.2.2 code and fails too (README below; not run here); no quirk for these streams, although its "permissive mode" handles other UBC quirks (042_11, 042_22, the EndOfFile page association) | `JBIG2Loader.cpp` lines 1910–1931 |
| hayro-jbig2 @82b252bc | refuses (`SymbolError::UnexpectedOob`) in strict and lenient mode alike; the streams are not in its tests | `src/decode/symbol.rs` `decode_refinement_bitmap` |
| PDF viewers | "No current PDF viewer can decode this file embedded in a PDF" | nico/power-jbig2-tests `README.md` @40c1d542 ("Mistakes in the Power JBIG2 files") |

nico's README, by the author of the SerenityOS decoder, reaches the same diagnosis for
`042_13`: an OOB in a decoder that is not meant to produce OOBs, at the first refinement x
offset of the first SDREFAGG dictionary, after REFAGGNINST = 1 and ID = 286. For `042_14` it
says "more likely the encoder wrote bad output for SDREFAGG=1 symbol dictionary segments".
The experiment above settles what the encoder wrote, for both streams.

**What a decoder must tolerate to produce `042.bmp`.** One change: in a symbol dictionary with
SDREFAGG = 1, decode a symbol with **REFAGGNINST = 1 as a text region with the parameters of
Table 17 and SBNUMINSTANCES = 1**, exactly as for REFAGGNINST > 1, instead of by 6.5.8.2.2.
This covers arithmetic and Huffman coding alike. Nothing else in these streams is
non-conforming apart from the EndOfFile segment's page association (SerenityOS's quirk),
which we already accept.

**Deferred compatibility analysis.** The tolerance cannot be a global switch, because it breaks 30 conforming
streams (evidence 3). A lenient decoder could apply it as a **fallback**. When the strict
decode of a symbol dictionary segment with SDREFAGG = 1 fails, decode that segment again from
its start with the draft reading. Keep the second result only if it succeeds, and only if it
exports exactly SDNUMEXSYMS symbols. For these two streams the strict decode fails within
6 bytes. A stream in the draft coding could, however, also decode wrongly without any error
under the strict reading. No detection rule is complete. The cost is a second decode of the
segment, and only for segments that already fail. Both streams stay on `refDeviations` (`Tests/AnnexH.lean`) and on the
`.refuse` list of `Tests/Pdf.lean`.

**Status (2026-12-16, task 6.10).** No decoder change: the strict decoder follows T.88. The
refusal is pinned: `refDeviations` now records the exact `errorLine` of each refusal, and
any other outcome fails the `annexh` suite.

## 2. Embedded PDF streams (task 7.4, 2026-12-16)

The comparison covered 160 streams, including 11 with globals. Strict decoding agreed
with both readers and the image dimensions in 115 cases. The following five cases
need a decision about the input itself. The remaining 40 have external bitmap evidence
below. The file stem identifies the source PDF in the corpus manifest.

| PDF | Reader evidence | Decision |
|---|---|---|
| `jbig2_file_header` | Both readers fail in embedded mode. | Reject in both modes. ISO 32000-1 §7.4.7 excludes the standalone file header. Never guess a different organization. |
| `bug_867501` | Both fail. The declared stream length cuts off the region data. | Reject in both modes. Never read beyond the PDF stream to recover pixels. |
| `bug_674771` | Both return 3562×851. The PDF declares 400×400. | Decode the actual JBIG2 page. Require the consumer to reject the mismatch with `checkDims` before placement. |
| `Jbig2_042_13` | jbig2dec fails. Poppler emits a white page. | Reject in both modes under §1. |
| `Jbig2_042_14` | jbig2dec fails. Poppler emits a white page. | Reject in both modes under §1. |

### Bitmap comparison

Keep strict decoding for the 38 entries below that produce a strict page. The two
`issue17871` streams refer to a segment after its retention ended (T.88 §7.2.4).
Strict decoding rejects them at offset 295. Allow this only with `graph.deadRefs`,
as in the lenient preset. The recovered images agree with jbig2dec.

For each row, dimensions and the SHA-1 of packed, black-is-one rows with padding
cleared matched the independent BMP raster. The two `Jbig2_042` rows match UBC
`042.bmp` (1728×2339, `ebfdf6e2fc5ff3ee2271c2fa19de0e52712046e8`). The other 38
match SerenityOS `bmp/bitmap.bmp` (399×400, `93611aabe6558d1041cc78656b740f1d1c3b62ed`).
Reader results compare each reader with that page. Features identify affected paths,
without assuming a particular cause for every Poppler difference.

| PDF | Feature | jbig2dec 0.20 | Poppler |
|---|---|---|---|
| `bitmap-composite-and-xnor-halftone` | halftone | match | different |
| `bitmap-composite-and-xnor-refine` | intermediate generic region | failed | match |
| `bitmap-composite-or-xor-replace-refine` | intermediate generic region | failed | match |
| `bitmap-halftone-composite` | halftone background fill | different | different |
| `bitmap-halftone-refine` | intermediate halftone region | different | match |
| `bitmap-halftone-skip-dummy` | halftone | match | different |
| `bitmap-halftone-skip-grid-template1` | halftone | match | different |
| `bitmap-halftone-skip-grid-template2` | halftone | match | different |
| `bitmap-halftone-skip-grid-template3` | halftone | match | different |
| `bitmap-halftone-skip-grid` | halftone | match | different |
| `bitmap-refine-customat-tpgron` | intermediate generic region | failed | different |
| `bitmap-refine-customat` | intermediate generic region | failed | match |
| `bitmap-refine-lossless` | intermediate generic region | failed | match |
| `bitmap-refine-page-subrect` | subrectangle refinement | different | match |
| `bitmap-refine-refine` | intermediate generic region | failed | match |
| `bitmap-refine-template1-tpgron` | intermediate generic region | failed | different |
| `bitmap-refine-template1` | intermediate generic region | failed | match |
| `bitmap-refine-tpgron` | intermediate generic region | failed | different |
| `bitmap-refine` | intermediate generic region | failed | match |
| `bitmap-symbol-context-reuse` | retained contexts | different | different |
| `bitmap-symbol-symhuff-texthuff` | Huffman symbols and text | match | different |
| `bitmap-symbol-symhuff-texthuffB10B13` | Huffman symbols and text | match | different |
| `bitmap-symbol-symhuffB5B3-texthuffB7B9B12` | Huffman symbols and text | match | different |
| `bitmap-symbol-symhuffcustom-texthuffcustom` | Huffman symbols and text | match | different |
| `bitmap-symbol-symhuffrefine-textrefine` | Huffman prefixes | failed | different |
| `bitmap-symbol-symhuffrefineone` | Huffman refinement state | different | match |
| `bitmap-symbol-symhuffrefineseveral` | Huffman prefixes | failed | different |
| `bitmap-symbol-texthuffrefine` | Huffman refinement state | failed | match |
| `bitmap-symbol-texthuffrefineB15` | Huffman refinement state | failed | match |
| `bitmap-symbol-texthuffrefinecustom` | long reference count | different | match |
| `bitmap-symbol-texthuffrefinecustomdims` | Huffman refinement state | failed | match |
| `bitmap-symbol-texthuffrefinecustompos` | Huffman refinement state | failed | match |
| `bitmap-symbol-texthuffrefinecustomposdims` | long reference count | different | match |
| `bitmap-symbol-texthuffrefinecustomsize` | Huffman refinement state | failed | match |
| `bitmap-trailing-7fff-stripped-harder-refine` | intermediate generic region | failed | match |
| `issue17871_bottom_right` | expired reference (lenient only) | match | different |
| `issue17871_top_right` | expired reference (lenient only) | match | different |
| `issue20439` | long reference count | different | match |
| `Jbig2_042_03` | MMR | match | different |
| `Jbig2_042_24` | page refinement | match | different |

## 3. Annex K conformance data (T.88 08/2018, Table K.1)

The strict suite in `Tests/AnnexK.lean` checks all ten supplied streams. It
counts only TT9 and TT10 as matching their reconstructed pages. It checks the
complete error for each of the other eight streams, including the byte offset
and both diagnostic fields. Offsets below start at zero.

| Stream | Strict result | Evidence |
|---|---|---|
| TT1 | Truncated text at 179 | Two changed bytes alter the symbol ID table. The fourth ID exhausts the segment before the fifth instance. |
| TT2 | Truncated MMR at 68 | The declared collective bitmap has only one byte, too few for the first run. |
| TT3, TT4, TT7 | Malformed symbol dictionary at 91 | Export runs leave the symbol index at zero. |
| TT5 | Malformed symbol dictionary at 86 | Same export failure in the first dictionary. |
| TT6 | Malformed symbol dictionary at 85 | Same export failure. |
| TT8 | Unsupported colour at page flags byte 40 | Its 38×8 reference is a 24-bit RGB BMP. Colour is outside Plan §1. |
| TT9, TT10 | One page each | Dimensions and all visible pixels match the reconstructed BMPs. |

The [Annex H audit](annex-h-audit.md) traces TT1 and compares the printed H.1
stream against both the figures and all three TT1 BMPs. The suite repeats the
BMP comparisons using the separate `jbig2dec/annex-h.jbig2` input. These three
page matches belong to H.1 alone.

The [TT2–TT7 audit](annex-k-audit.md) reproduces the first dictionary failures
and independent reference defects. In TT3–TT7 the implementation reaches its
export run budget before the negative run found by the audit. Section 6.5.10
specifies no such budget. Whether it excludes otherwise valid inputs with many
empty runs remains a separate question.

## 4. End of a known-length arithmetic slice

Both modes supply virtual FF bytes at the end of the slice. Decoding can
therefore succeed on truncated arithmetic data. A successful result does
not certify the presence of the FF AC marker. The reader resumes at the
declared boundary. T.88 E.3.6 leaves error recovery unspecified. For an
unknown-length arithmetic generic region the file parser must locate a real
delimiter before the four-byte row count. See the [arithmetic audit](audit/mq.md).
