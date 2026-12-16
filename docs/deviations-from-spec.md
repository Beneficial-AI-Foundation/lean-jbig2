# Stream deviations and reader disagreements

This report separates malformed inputs, resource refusals and disagreements
with other readers. The [clause map](standard.md) uses the consolidated
T.88 (08/2018) text. Under 6.1 a decoder can recover from some producer
violations. Even the default `strict` preset tolerates selected violations.
[Options](api.md#options-decodeoptions) describe the changes in `lenient`.
Neither preset certifies the input.

## 1. `042_13.jb2` and `042_14.jb2` use text coding for one-instance refinement

**Streams.** `artifex-tests/jbig2/042_13.jb2` (arithmetic) and `042_14.jb2` (Huffman) are
from the UBC "Power JBIG2" suite. Copies of them are embedded in the PDFs under
`artifex-tests/pdf/Jbig2_042_13/` and `Jbig2_042_14/`. The suite's `index.html` dates both
streams **21 March 1999** ("Symbol Region, Ref-Agg", `sr:refdict`, and the Huffman variant
`sr:huff:refdict`). That is before T.88 was approved (02/2000). The published reference image
is `042.bmp` (1728×2339), the same image as the other `042_*` streams.

**Structure** (`scripts/walk-segments.py`). Both streams have seven segments.

| # | Type | What it is |
|---|---|---|
| 0 | 62 | extension (the encoder's comment) |
| 1 | 48 | page information |
| 2 | 0 | symbol dictionary, SDREFAGG = 0, 468 new symbols, all exported |
| 3 | 0 | symbol dictionary referring to segment 2, SDREFAGG = 1, SDRTEMPLATE = 0, GRAT = (−1, −1, −1, −1), 1972 new symbols, 2440 exported |
| 4 | 7 | immediate lossless text region referring to segment 3 |
| 5 | 49 | end of page |
| 6 | 51 | end of file |

In `042_13`, segment 3 has flags 0x0002 (SDHUFF = 0, SDTEMPLATE = 0). The segment data start at byte
5811 and the coded symbols start at 5833. In `042_14`, segment 3 has flags 0x0003 (SDHUFF = 1, standard tables B.4, B.2, B.1, B.1).
The segment data start at byte 7715 and the coded symbols start at 7729.

**What T.88 requires** (6.5.8.2, [checked against the 2018 edition](audit/symbol.md)). The branch depends on REFAGGNINST.

* If REFAGGNINST > 1, the bitmap is a text region, with the parameters of Table 17
  (6.5.8.2 step 2).
* If REFAGGNINST = 1, the bitmap is decoded by **6.5.8.2.2** (step 3). The decoder reads the
  symbol ID (IAID, or SBSYMCODELEN raw bits under Huffman), then RDX and RDY (IARDX and IARDY,
  or Table B.15). Under Huffman it then reads BMSIZE (B.1) and byte-aligns. Finally it runs
  one generic refinement with the parameters of Table 18.

**Where the standard reading fails.** Both presets use the published branch.
The [dictionary replay](audit/symbol.md#replaying-the-two-legacy-prefixes)
and [text trace](audit/text.md#dictionary-call-sites-and-legacy-data)
give hashes and reproducible bit checks. These are zero-based file offsets.

| Stream | Segment 3 under 6.5.8.2.2 | First diagnostic |
|---|---|---|
| `042_13` | Height delta, width delta and instance count all decode to 1. IAID gives 286. The IARDX decisions `1000` encode negative zero, an OOB where a numerical X offset is required. | `malformed symbolDict 5837 11 1`. Offset 5837 is the position before reading IARDX. |
| `042_14` | The same three initial values lead to ID 0, both offsets zero and BMSIZE zero. With implicit arithmetic fill (§4), the next DW is zero and the second symbol requests 24 instances. Its first ID begins at bit 54 of the coded payload, byte 7735. ID 3745 exceeds even the full 2440-symbol table, with only 469 symbols available. | `malformed huffman 7735 0 0` |

[Tests/AnnexH](../Tests/AnnexH.lean) `refDeviations` checks both exact
strict errors against the standalone inputs. [Tests/Pdf](../Tests/Pdf.lean)
requires both modes to refuse their embedded copies. No alternate
one-instance coding is enabled.

**Historical experiment (task 6.10).** Interpreting even one instance
as a Table 17 text region consumes strip T, first S, symbol ID, RI
and, if refined, RDW, RDH, RDX and RDY. Huffman coding also has RSIZE
for a refinement. This is consistent with the observed streams. Their
dates suggest a pre-standard draft, but no draft text was available.
The following experiment predates the current corpus and was not repeated
as part of the final audit.

1. *Draft reading.* We changed one line of `JBIG2/SymbolDict.lean` (`symbolBitmap`) so that
   REFAGGNINST = 1 takes the same path as REFAGGNINST > 1, using `aggParams` with SBNUMINSTANCES = 1,
   that is Table 17 with SBSYMCODELEN = ⌈log₂(SDNUMINSYMS + SDNUMNEWSYMS)⌉ and the contexts
   shared across the dictionary. Nothing else was changed. With that change **both streams
   decode, and their page equals `042.bmp` with 0 differing pixels** (371 671 black pixels in
   each). The comparison read the BMP as `Tests/AnnexH.lean` does. This experiment was not
   committed.
2. *Effect on other inputs.* The same modified decoder was run on all
   379 `.jb2`/`.jbig2` files in `corpus/files`. Only 33 files gave a different result.
   The variant decoded `042_13` and `042_14`. It failed on **31 previously
   decodable files (30 distinct streams)**, including 20 hayro `symbol_*refine*`/`*aggregate*` streams, 9 SerenityOS
   `bitmap-symbol-*refine*`/`*refagg*` streams (each of which decodes to `bitmap.bmp` under
   the strict reading), and **`annex-h.jbig2`, the example bitstream of T.88 Annex H itself**.
   `annex-h.jbig2` is counted twice in the 31, once under `jbig2dec/` and once under
   `serenity/`.

**Other readers.** The historical comparison used the versions below.
For jbig2dec a fatal diagnostic counts as a failed decode even if the
process writes a white page and exits successfully.

| Reader or report | Evidence |
|---|---|
| jbig2dec 0.20 | `test_jbig2dec.py` marks both `known_WHITE_PAGE_DECODED`. The live hashes reproduce those white pages. |
| SerenityOS `5ed64982`, `0add8d93` | `JBIG2Loader.cpp` lines 1910–1931 use 6.5.8.2.2 with a non-OOB X check. No draft fallback was found. This was source inspection only. |
| hayro-jbig2 `82b252bc` | `decode_refinement_bitmap` in `src/decode/symbol.rs` rejects unexpected OOB in either mode. |
| nico/power-jbig2-tests `40c1d542` | Its README identifies the illegal IARDX after ID 286 in `042_13` and suspects a dictionary encoder problem in `042_14`. |

A retry on failure would cost a second dictionary decode and could
miss other draft streams if the first interpretation succeeded with
wrong pixels. Neither preset retries. The earlier experiment supports
this decision without establishing which encoder revision produced
the streams.

## 2. Embedded PDF streams (task 7.4, 2026-12-16)

ISO 32000-1 §7.4.7 requires a single embedded page, separate globals
and no standalone header, end of page or EOF. The [file audit](audit/file.md#embedded-order-and-pdf-contract)
explains the tolerances. Both modes accept embedded end markers and
page-zero segments in main. Both combine the two buffers in logical
segment-number order before validation, preserving physical offsets.
[Embedded order tests](../Tests/EmbeddedOrder.lean) cover shuffled data,
interleaved releases and duplicate numbers.

The comparison covered 160 streams, including 11 with globals. Strict decoding agreed
with both readers and the image dimensions in 115 cases. The following five cases
involve input errors or a dimension mismatch. The remaining 40 have external bitmap evidence
below. The file stem identifies the source PDF in the corpus manifest.

| PDF | Reader evidence | Decision |
|---|---|---|
| `jbig2_file_header` | Both readers fail in embedded mode. | Reject in both modes. ISO 32000-1 §7.4.7 excludes the standalone file header. Never guess a different organization. |
| `bug_867501` | Both fail. The declared stream length cuts off the region data. | Reject in both modes. Never read beyond the PDF stream to recover pixels. |
| `bug_674771` | Both return 3562×851. The PDF declares 400×400. | Decode the actual JBIG2 page. Require the consumer to reject the mismatch with `checkDims` before placement. |
| `Jbig2_042_13` | jbig2dec fails. Poppler emits a white page. | Reject in both modes under §1. |
| `Jbig2_042_14` | jbig2dec fails. Poppler emits a white page. | Reject in both modes under §1. |

The first two failures are `truncated file 11 167837696 127` and
`truncated file 33 33554432 45` respectively. The two embedded
Power JBIG2 files give `malformed symbolDict 5790 11 1` and
`malformed huffman 7688 0 0`. These offsets refer to the extracted
stream, so they differ from the standalone offsets in §1.

### Bitmap comparison

Strict decoding succeeds on 38 of the 40 entries below. The two
`issue17871` streams refer to a segment after its retention ended (T.88 §7.2.4).
Strict decoding rejects them with `malformed segmentGraph 295 2 1`.
With only `graph.deadRefs` enabled, the next failure is `malformed page 356 2 1`.
Segment 3 requests XOR despite the fixed OR page default. Recovery also needs
`lenientOp` to honour the region operator. The recovered images agree with jbig2dec.

In the task 7.4 comparison, dimensions and the SHA-1 of packed, black-is-one rows with padding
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

[Tests/AnnexK](../Tests/AnnexK.lean) compares decoded pages to
reconstructions for TT9 and TT10 and checks the complete strict
diagnostics for TT1–TT8. Offsets start at zero. The final two numbers
are error fields `a` and `b`. The [archive inventory](audit/profile.md#annex-k-inventory-and-discrepancies)
checks all 26 members. All twelve supplied reconstruction images agree
with their originals, independently of what the codestreams decode to.

| Stream | Result | Evidence |
|---|---|---|
| TT1 | `truncated text 179 2 0` | Two changes in the symbol ID table exhaust the segment after the fourth ID, before the fifth instance. |
| TT2 | `truncated mmr 68 0 0` | The one-byte collective bitmap cannot complete the first white run. |
| TT3, TT4, TT7 | `malformed symbolDict 91 0 9` | Eleven zero IAEX runs then −5. |
| TT5 | `malformed symbolDict 86 0 9` | Seven zeros then −76. |
| TT6 | `malformed symbolDict 85 0 9` | Eleven zeros then −5. |
| TT8 | `unsupported page 40 129 0` | Page flag bit 7 requires transparency. The 38×8 reference uses RGB. The stream also omits the file colour declaration and uses OR for coloured text. |
| TT9, TT10 | One 1728×2339 page each, every visible pixel matches | TT9 uses MMR despite the Huffman label. TT10 uses arithmetic coding. |

The [Annex H audit](annex-h-audit.md) compares the printed H.1 stream
to the figures and all three TT1 BMPs. Those matches belong to H.1 alone.
The [TT2–TT7 audit](annex-k-audit.md) reproduces the first dictionary
failures. In TT3–TT7 implicit arithmetic fill produces the **negative**
runs above before the current work limit. The earlier work guard
stopped among the zeros with identical error fields. Only the run trace
and the specific bound identify the cause.

## 4. End of a known-length arithmetic slice

Both modes supply virtual FF bytes at the end of the slice. Decoding can
therefore succeed on truncated arithmetic data. A successful result does
not certify the presence of the FF AC marker. The reader resumes at the
declared boundary. T.88 E.3.6 leaves error recovery unspecified. For an
unknown-length arithmetic generic region the file parser must locate a real
delimiter before the four-byte row count. See the [arithmetic audit](audit/mq.md).

## 5. What the two presets accept

| Case | Current behavior and evidence |
|---|---|
| Page association and ordering | Both tolerate a nonzero EOF association by default and early local resources. In the [186-file inventory](audit/syntax.md#reproduce-the-corpus-observations), 27 have a nonzero EOF page, 27 start a page before its information. Regions before information still fail. |
| Repeated and expired references | Both check repeated references against the incoming live set before applying clears. A later reference to a released segment fails strictly. For example, the 15 T.89 `*-stripe` files reuse a released pattern dictionary. Enabling `graph.deadRefs` alone reproduces all 15 published hashes. See the [retention audit](audit/syntax.md#retention-and-lifetimes). |
| Operators, refinement and stripes | Strict checks the page default at placement and applies refinement geometry and operator checks. Lenient relaxes those checks. Both tolerate some missing declarations and writes across stripe boundaries. [Page policy](audit/page.md#page-policy-and-regressions-86p1) includes the zero baseline for the first end row. |
| Template and colour flags | Both use the region's active template even with a missing file declaration. A file colour declaration alone permits bilevel input. An actual transparent page, palette or colour region remains unsupported. [EXTTEMPLATE](audit/bitmap.md#exttemplate-findings) is ignored outside arithmetic template zero. Both reject forbidden MMR templates and halftone skip. |
| Inactive fields | Both accept [042_11](audit/text.md#segment-inputs) with refinement Huffman selectors set although SBREFINE is zero and [042_22](audit/symbol.md#flag-and-at-policy) with SDRTEMPLATE set without refinement. Even unused custom selectors consume references. These are producer violations. |
| Padding and MMR | Both ignore unused final data bits as required by 7.1. They also tolerate some nonzero internal fill. Both require EOFB on every Annex C MMR plane and before the unknown-length MMR delimiter. See [padding](audit/mmr.md#padding-and-row-policy) and [marker checks](audit/mmr.md#mandatory-marker-verification). |

**Limits are separate from validity.** [Dictionary work limits](audit/symbol.md#resource-policy)
permit `n + 1024` empty classes for `n` new symbols and `2 * t + 2 + 1024`
export runs for `t` input plus new symbols. Zero-length runs count and
toggle the export flag. Even zero total requires one zero. Exceeding
either guard reports `limitExceeded .work` in both modes, including on
otherwise conforming data.

Both presets also check the combined retained dictionary, region and
buffered page bytes after releases on continued steps. Lenient
`graph.deadRefs` can keep more data. In [retainedChecks](../Tests/Decode.lean)
the same text step releases a six-byte dictionary in strict mode and
retains it in lenient mode. A 12-byte limit admits the strict page,
while the lenient path needs 18. A successful strict decode therefore
does not guarantee a successful lenient decode under identical limits.

## 6. Reproduction and results

I ran these checks at `6667854` on 2026-12-16 with the [corpus](corpus.md)
installed, jbig2dec 0.20 and Poppler pdfimages 25.03.0.

```sh
lake build
lake build tests
JBIG2_CORPUS=1 lake exe tests
python3 -I scripts/check-annex-h.py
python3 -I scripts/check-annex-k.py
```

All 37 full-corpus suites passed. The rows below count different checks
on overlapping groups of files. A recorded disagreement is a passing
test only when it meets the suite's expectations.

| Check | Result |
|---|---|
| [Standalone differential](../Tests/Decode.lean) | Of 374 parsed streams with supported types, 336 decoded strictly. There were 257 agreements with jbig2dec (same pages or both failed) and 116 known differences. For `malformed_symbol_dictionary_empty_height_classes.jbig2` the suite checked Lean's refusal alone, since jbig2dec 0.20 does not terminate. |
| [Published checksums](../Tests/AnnexH.lean) | All 67 files present. jbig2dec reproduced 67 published hashes. Lean matched 65, including 15 with `deadRefs` after strict refusal. The two white-page hashes in §1 are excluded from Lean's positive comparisons. |
| [Source BMPs](../Tests/AnnexH.lean) | 142 pages matched, including 117 SerenityOS cases. Two expected strict refusals (§1). This comparison does not read hayro PNGs. |
| [Embedded API](../Tests/Api.lean) | 160 images, 11 with globals. 154 strict successes, two additional lenient successes and four refusals. 155 decoded dimensions agreed with the PDF sidecars. The exception was `bug_674771`. |
| [PDF readers](../Tests/Pdf.lean) | 115 matched both readers, 12 matched jbig2dec alone in the ordinary comparison, 31 met known deviation expectations and two were lenient-only. Zero unchecked or unexplained. Across those categories Poppler matched 135, differed on 23 and failed on two. |
| [Annex H](annex-h-audit.md) and [Annex K](annex-k-audit.md) | Both scripts reproduced their traces and external comparisons. The suite verified three H.1 pages, the eight diagnostics in §3 and the two positive Annex K pages. The [separate replay](annex-k-audit.md#replaying-the-refusals) also compared the presets on the refused files. |

The defaults and the full run exercise the same code. The latter expands
the fixture lists. Neither the differential counts nor [C11](../JBIG2Spec/C11.lean)
establish that every accepted stream conforms to T.88.
