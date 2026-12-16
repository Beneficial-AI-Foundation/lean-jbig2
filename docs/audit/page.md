# Page composition and striping

**Resolved pixel defect (8.6r1).** At revision `c98e577` the two-pixel
example from the [bitmap audit](bitmap.md#page-reference-before-allocation)
produces the expected `01` for both heights in both modes. The 8.6p1
recheck at `9fa586c` reproduced all twelve samples below. No additional
conforming pixel defect was found. The [policy decisions](#page-policy-and-regressions-86p1)
apply to both public file decoders.

Original review at revision `2ce7bdfd5980a5c6d87cec740ba35b7c3e543f6a` on 2026-12-16.
All references use the printed pages of [T.88 (08/2018)](../standard.md).
I checked the layout extraction in `.lake/references/t88.txt` and inspected the
PDF diagrams for Figures 30–31 and 55–57. To repeat, use
`pdftotext -layout docs/ITU-T_T_88__08_2018.pdf -` and open PDF pages 66–67
and 89–91 (add 12 to printed page numbers). Sections 8.1–2 specify the final
pixels. The alternative buffering strategies, examples and progressive display
suggestions do not require a specific allocation or drawing schedule. Clause 11
on page break-up is informative. The review covers bi-level output only.

## Header fields and operators

| Clause and printed page | Requirement and declaration | Evidence and disposition |
|---|---|---|
| 5.4.2–4, 5.5–6 p. 12, 7.4.1 pp. 54–55, Figs 30–31 | [parseRegionInfo](../../JBIG2/Region.lean) takes big-endian width, height, X and Y as four unsigned 32-bit values followed by one flag byte. Page locations use a zero-based top-left origin, X right, Y down. | Matches. No signed exception for X/Y. `parseRegionInfo_spec` covers the 17-byte advance. `decodeRegionFlags_ok` permits external codes 0–4 only, with other bits clear. Reserved high nibble or codes 5–7 are malformed. Colour bit 3 requires REPLACE, then returns unsupported. |
| 4.3 p. 11, 7.4.1.5 p. 55, 8.2 pp. 83–84 | [CombOp.apply](../../JBIG2Spec/Bitmap.lean) uses destination then source. In input order 00, 01, 10, 11 the outputs for OR, AND, XOR, XNOR, REPLACE are respectively `0111`, `0001`, `0110`, `1001`, `0101`. | All 20 entries match `CombOp.apply_table`. [c5_combine and c5_frame](../../JBIG2Spec/CombineEquiv.lean) give the pixel rule and preserve pixels outside the translated rectangle. |
| 6.4.5 pp. 29–30, 7.4.3.1.1 p. 60 | [decodeTextFlags](../../JBIG2/SegmentData.lean) takes SBCOMBOP from bits 7–8 (codes 0–3) and SBDEFPIXEL from bit 9. [Text.initLoop and place](../../JBIG2Spec/Text.lean) fill the region and draw clipped instances using these fields. | Matches for bi-level text. `decodeTextFlags_ok` and [text audit](text.md). REPLACE in Table 9 belongs to colour only. |
| 6.6.5.2 p. 44, 7.4.5.1.1 pp. 70–71 | `decodeHalftoneFlags` takes HCOMBOP from bits 4–6 (codes 0–4) and HDEFPIXEL from bit 7. [Halftone.decode and renderRow](../../JBIG2Spec/Halftone.lean) fill the region and draw clipped patterns. | Matches. `decodeHalftoneFlags_ok` and [pattern audit](pattern.md). Neither internal operator replaces the external operator at page placement. Generic GBCOMBOP in Table 2 p. 15 is unused for bi-level data. |
| 7.4.8.1–6 pp. 77–79, Figs 55–57 | [parsePageInfo](../../JBIG2/PageInfo.lean) reads exactly 19 bytes, preserving width, height, X/Y pixels per metre (0 unknown), flags and striping. Height `FFFFFFFF` requires striping. | Matches. `parsePageInfo_spec`, `checkPageSize` and `expectEnd`. The width is checked even for an unknown height. Growth is checked against page limits. |
| 7.4.8.5 p. 78 | `decodePageFlags` reads eventual losslessness (0), refinement permission (1), default pixel (2), default operator (3–4, codes 0–3), auxiliary-buffer permission (5), override permission (6), colour (7). | Layout matches. Bit 0 is metadata. Bit 7 returns unsupported, excluding transparent backgrounds. Permissions 1, 5 and 6 have separate dispositions below. |

## Page lifecycle and placement

[PageState](../../JBIG2/Page.lean) and [its specification](../../JBIG2Spec/Decode/Page.lean)
are connected by `toSpec_new`, `toSpec_ensureRows`, `toSpec_placeRegion`,
`toSpec_endOfStripe` and `toSpec_finish`. The control proofs
[step_sim and walk_sim](../../JBIG2Spec/Decode/Control.lean) preserve agreement
including errors. These proofs transfer any shared interpretation of the rules.
The [page tests](../../Tests/Page.lean) now include the complete-file
experiments below as well as the original direct checks.

| Clause and printed page | Check | Disposition |
|---|---|---|
| 7.3.2 p. 54, 7.4.8 p. 77, 7.4.9 p. 79 | [checkPage and validateV](../../JBIG2/Structure.lean) require earlier page information for regions, end of stripe and end of page, reject duplicate information and segments after page end. `checkEnded` requires closure of declared pages in file organizations. | Both presets tolerate early page-local resources outside `SegmentType.needsPageInfo`. See sample 9 and the [graph policy](syntax.md#graph-policy-replays). Embedded streams can finish without an explicit end of page. The default EOF page-association tolerance is independent of page placement. |
| 8.1 p. 82, 8.2 steps 1–5a pp. 83–84 | [Control.step](../../JBIG2/Decode.lean) follows segment order separately per page. `new` and `ensureRows` fill untouched rows with bit 2. `placeRegion` translates the decoded bitmap to X/Y, growing unknown-height pages before drawing. The destination bounds clip writes. | Matches ordinary placement. `defaultPixelChecks`, `outsideChecks`, `operatorChecks`. With unknown-length generic data the actual row count determines the decoded height. Section 8.2 describes the final page contents without specifying a rejection for overhang. |
| 7.3 p. 53, 7.4.8.5 p. 78, 8.2 steps 5a–b p. 83 | All direct regions, including intermediate ones, must use the default operator unless bit 6 permits overrides. `PageState.regionOp` checks at placement. | `overrideChecks` and sample 8. Strict rejects an unauthorized immediate operator, lenient uses the supplied operator. Both store intermediate direct regions without a placement check. See the consumed and unused cases below. |
| 7.3.1 pp. 53–54, 7.4.7.4–5 pp. 76–77, Table 38, 8.2 steps 5b,d,e and 6 pp. 83–84 | An intermediate result carries location and operator in the store. A single refinement consumes it, replaces it under a new association or draws it and releases it. [regionMismatch and decodeRefineSegment](../../JBIG2/RefineSegment.lean) compare width, height, X, Y and operator. | Matches valid chains. Strict requires equality and zero displacement. `lenientRefine` permits differences, using referred minus current position and drawing at the new location. The graph still checks the single non-extension consumer rule. Unused auxiliaries can be discarded without diagnosing step 6's recommendation. |
| 7.4.7.4–5 pp. 76–77, 8.2 step 5c p. 83 and Example 4 p. 85 | A refinement without references reads the current page area in order and replaces it. `Control.refineReference` supplies the page, `pageArea` crops it. The operator check exempts this case from the page default. | Strict requires REPLACE. Lenient accepts other operators and uses the given one. Unallocated rows now supply the page default within the page width. See the replay below. |

## Stripes

* **Size convention.** Section 7.4.8.6 p. 79 defines a distance between end
  coordinates, with zero as the initial baseline. `PageState.endOfStripe`
  compares the first row index `r` against the 15-bit maximum, then compares
  `r - previous` for each later stripe. This follows the literal distance rule.
  The end row itself is included, so the first stripe actually has `r + 1`
  rows. With maximum 1 and first end row 1, sample 1 returns two rows.
  The buffering example in 8.2 step 2 p. 83 suggests initial capacity equal
  to the maximum, which would be one row short at that boundary. The current
  implementation grows to `r + 1` safely. Retain the explicit distance
  test in both modes. Step 2 offers alternative buffering strategies,
  while 7.4.8.6 defines the field. In particular the first end row may
  equal the maximum. An encoder targeting a fixed buffer of M rows can
  choose an initial end row below M.
  [pageFits and finishPage](../../JBIG2Encode/Encode.lean) also use
  `height - 1` for a single stripe. [paintedPage_endOfStripe and finalPage_finish](../../JBIG2Spec/RoundTrip/Page.lean)
  cover those writers. `stripedChecks` exercises the first and subsequent bounds.
* **Syntax and height.** Sections 7.4.8.6, 7.4.9 and 7.4.10 p. 79. `parseEndOfStripe_spec`
  and `parseEndOfPage_spec` check four and zero bytes respectively.
  Bit 15 enables stripes. Both modes reject a stripe on an unstriped page,
  non-increasing indices, an index outside a known page and excessive
  distances (`malformed .page`, details `b = 2…5`). Unknown height needs
  at least one stripe (`b = 6`). `finalHeight` uses last end row plus one for
  unknown height and retains the declared height otherwise. `finish` crops
  any excess physical rows.
* **Invalid streams accepted.** Sections 7.4.9–10 prohibit regions after the
  last stripe of an unknown-height page and changes across stripe boundaries.
  The state tracks the latest end row but does not check earlier writes below
  it or later writes on or above it. Samples 2–4 demonstrate actual changes.
  In both modes keep the full-buffer result in decoding order. A region
  bounding box alone cannot tell whether a pixel changed. For example,
  7.4.10 Note 3 describes text crossing a boundary with each appearance
  clipped to its stripe. Intermediate regions also need not write to
  the page on arrival. The decoder retains the size and row-order
  checks above without inferring a violation from geometry alone.

## Complete-file replay

The first evaluation builds two sequential files, each with a 2×1 refinement
at the origin, template 1, no typical prediction, default pixel 1, maximum
stripe size 1 and end row 0. Only the height field differs. Each result pair
lists the production and specification pages. The outer order is known then
unknown height, each with default then lenient options. The second evaluation
independently constructs the expected coding decisions using the reference encoder.

```lean
import JBIG2Encode.Refine
import JBIG2Spec.Decode
open JBIG2
def seg (i t : Nat) (d : List UInt8) : List UInt8 :=
  be32 i ++ [t.toUInt8, 0, if t = 51 then 0 else 1] ++ be32 d.length ++ d
def info (h f s : Nat) :=
  seg 0 48 (be32 2 ++ be32 h ++ be32 0 ++ be32 0 ++ [f.toUInt8] ++ be16 s)
def eos (i y : Nat) := seg i 50 (be32 y)
def region (w h x y op : Nat) :=
  be32 w ++ be32 h ++ be32 x ++ be32 y ++ [op.toUInt8]
def ref (i : Nat) := seg i 42 (region 2 1 0 0 4 ++ [1, 0x3F, 0xFF, 0xAC])
def file (d : List UInt8) (n : Nat) :=
  pack (fileId ++ [1] ++ be32 1 ++ d ++ seg n 49 [] ++ seg (n+1) 51 [])
def check (d : ByteArray) (opt : DecodeOptions) :=
  let fast := (decodeFile Limits.default d opt).map (Array.map Page.toSpec)
  let spec := Spec.decodeFile Limits.default d opt
  [fast, spec].map fun r => match r with
    | .error e => toString (repr e)
    | .ok ps => toString (repr (ps.toList.map (fun p : Spec.Page => p.bitmap.rows)))
#eval [1, unknownPageHeight].map fun h =>
  ([{}, DecodeOptions.lenient] : List DecodeOptions).map fun opt =>
    check (file (info h 6 0x8001 ++ ref 1 ++ eos 2 0) 3) opt
#eval
  let p : Spec.Refine.Params :=
    {width := 2, height := 1, grTemplate := 1, reference := .new 2 1 true, atPixels := []}
  let b : Spec.Bitmap := ⟨2, 1, [[false, true]]⟩
  (Encode.Refine.encode p b, Encode.Refine.encodeBytes p b)
def white (i y op : Nat) := seg i 38 (region 2 1 0 y op ++ [1, 0x80])
def aux (op : Nat) :=
  let b := region 2 1 0 0 op ++ [1, 0x80]
  be32 1 ++ [36, 1, 1] ++ be32 b.length ++ b
def draw :=
  let b := region 2 1 0 0 0 ++ [1, 0x3F, 0xFF, 0xAC]
  be32 2 ++ [42, 0x20, 1, 1] ++ be32 b.length ++ b
def u := info unknownPageHeight 12 0x8001
def samples := [
  file (u ++ eos 1 1) 2,
  file (u ++ white 1 1 1 ++ eos 2 0 ++ eos 3 1) 4,
  file (u ++ eos 1 0 ++ white 2 0 1 ++ eos 3 1) 4,
  file (u ++ eos 1 0 ++ white 2 0 1) 3,
  file (info 1 4 0 ++ ref 1) 2,
  file (info 1 2 0 ++ aux 0 ++ draw) 3,
  file (info 1 32 0 ++ aux 1) 2,
  file (info 1 4 0 ++ white 1 0 1) 2,
  file (seg 0 62 (be32 0x20000000 ++ [0]) ++
    seg 1 48 ((info 1 0 0).drop 11)) 2,
  file (info 1 6 0 ++ seg 1 42 (region 2 1 0 0 0 ++ [1, 0x3F, 0xFF, 0xAC])) 2,
  file (info 1 98 0 ++ aux 1 ++ draw) 3,
  file (info 1 34 0 ++ aux 0 ++ draw) 3]
#eval samples.map fun d => [check d {}, check d .lenient]
```

Run the fenced block as a Lean scratch file in the built checkout or pipe it
to `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false --stdin`.
At the original revision the four known-height results were `[[false, true]]`
and all four unknown-height results were `[[false, false]]`. On replay at
`c98e577` all eight results were `[[false, true]]`. The encoder returned
`([(192, false), (384, true)], [63, 255, 172])`, exactly the contexts and
`3F FF AC` payload predicted by the [register calculation](bitmap.md#page-reference-before-allocation).

The unknown page starts with zero allocated rows. The refinement reads
`ps.bitmap` before `placeRegion` grows it. The corrected crop fills missing
rows inside the page width with the page default and preserves allocated
pixels. [refinementChecks](../../Tests/Page.lean) tests production and
specification `decodeFile` and `decodeEmbedded` in both modes, both heights
and with both defaults. With default zero the same payload produces `00`.

The direct crop test reads 4×2 at (1,1) from a 4×2 buffer with a single
one at (2,1). It expects `0100/1110` with filling enabled and `0100/0000`
otherwise. The last column lies beyond the page. At Y = `FFFFFFFF` the
packed crop still takes two bytes and gives `1110/1110` at X = 1 or
`0000/0000` at X = 4. In the stream test with this Y and unknown height,
both decoders reject page growth with `limitExceeded .pageSide` at stage
`page` under `Limits.tight`. The [crop allocations](../../JBIG2/RefineSegment.lean)
depend on the region dimensions and clipped width, independently of Y.

The last evaluation exercises additional boundaries. Each entry reports both
decoders, first default options and then lenient. A slash separates rows.

| Sample | Input condition | Observed in both modes unless specified |
|---|---|---|
| 1 | Maximum 1, first end row 1 | `11/11` |
| 2 | Clear row 1 before declaring end row 0, then end row 1 | `11/00` |
| 3 | Declare end row 0, then clear row 0 before end row 1 | `00/11` |
| 4 | Clear row 0 after the last end-of-stripe segment | `00` |
| 5 | Page bit 1 clear, immediate page refinement | `01` |
| 6 | Page bit 5 clear, retained intermediate generic and immediate refinement of it | `00` |
| 7 | Override forbidden, intermediate AND on default OR page, never drawn | `00` |
| 8 | Override forbidden, immediate AND on default OR page initially filled with ones | Strict `malformed .page` offset 54, `a = 1`, `b = 1`. Lenient `00` |
| 9 | Page-associated extension before page information | `00` |
| 10 | No-reference refinement with OR instead of REPLACE | Strict `malformed .refine` offset 54, `a = 0`, `b = 2`. Lenient `11` |
| 11 | Overrides permitted, auxiliary AND but refining segment OR | Strict `malformed .refine` offset 85, `a = 4`, `b = 3`. Lenient `00` |
| 12 | Retained auxiliary then refinement, page bits 1 and 5 set | `00` |

## Page policy and regressions (8.6p1)

Clause 6.1 p. 13 leaves recovery from a violated stream restriction
unspecified. The decisions below keep the existing bounded decoding
behavior. A successful strict decode does not certify all producer
restrictions. Run `lake build tests && lake exe tests` and check the
`page` suite. `policyChecks` checks the exact error or every output pixel
for 26 single-page files and one page-order file in both presets and
both decoders (108 comparisons). `policyCases` starts with samples 1–12
in table order. Further controls isolate each permission and boundary.

* **Flags 1 and 5.** A producer must set bit 1 for refinement region
  segments and bit 5 for regions requiring auxiliary buffers (7.3,
  7.4.8.5, 8.2 step 5). Both presets follow the actual segment type
  and references even if a permission is missing. The page-reference
  path still uses the current page pixels (sample 5). The auxiliary
  path still stores, consumes and releases the intermediate bitmap
  (6 and 12). Ordinary retention, resource and reference checks apply.
  Internal symbol refinements do not themselves constitute refinement
  region segments.
* **Flag 6 and refinement operators.** Keep the operator check at
  placement. For a direct region, bit 6 clear requires the page operator
  even when the region is intermediate. An unused mismatched auxiliary
  has no page effect (7). If a matching AND refinement consumes it on
  an OR page (flags 38 decimal), strict fails at the **refining**
  payload, `malformed .page` offset 85, `a = 1, b = 1`. Lenient draws
  `00`. With bit 6 set (102 decimal) both draw `00`. An immediate direct
  AND likewise succeeds when permitted (68 decimal, compare sample 8).
  Samples 10 and 11 fail earlier in strict mode on the refinement rules
  themselves. `lenientRefine` controls those checks and `lenientOp`
  controls the page default check. Page refinement without a reference
  requires REPLACE even when the page default is OR.
* **Stripe controls.** With maximum zero, first end row zero returns
  one row. With maximum one, declaring row zero, clearing row one,
  then declaring row one returns `11/00`. Compare samples 2–4 for
  illegal writes. Known height permits striping without a marker.
  For unknown height both presets reject a clear striped bit at byte
  41 (detail 1) and a missing marker at page end at byte 54 (detail 6).
  An unstriped marker, repeated row and row past known height give
  details 2, 3 and 4. Excess distance gives detail 5 on either the
  first or second marker (offset 54 or 69).
* **Page order.** Require information before regions and page trailers.
  A region at header offset 13 before page information fails at
  `segmentGraph` with `a = 0, b = 1` in both modes. Keep accepting
  early local metadata such as sample 9, consistent with the
  [27 observed files](syntax.md#reproduce-the-corpus-observations).
  Global resources may precede any page. Section 7.2.6 p. 51 requires
  page number 1 first. Both presets also preserve a lone page numbered
  2 as a compatibility case (`GraphPolicy.association`). Segment
  precedence follows 7.1, including the [embedded sort](file.md#embedded-order-and-pdf-contract).
  The file API uses `pageNumbers` and `orderPages` to return pages by
  information-segment order. In `orderedPages`, information for 1, 3, 2
  is followed by page ends 2, 3, 1. Both presets return 1, 3, 2 with
  the respective widths. This API choice is separate from the order of
  drawing operations within each page.
