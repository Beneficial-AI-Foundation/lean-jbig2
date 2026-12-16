# Bitmap operators, generic regions and refinement

**Result.** The five combination operators, all seven template layouts,
their nominal adaptive pixels and all seven typical-prediction contexts
match the 2018 text and diagrams. Generic regions preserve unused
EXTTEMPLATE bits and enforce zero GBTEMPLATE for MMR (8.6m3).
Page refinement supplies the correct
default pixel on striped pages of unknown height (8.6r1).

Originally reviewed 2026-12-16 at `df67c59e71f21af97c1489b75831c9d323174257`.
Source is the [verified ITU-T T.88 (08/2018) PDF](../standard.md#11-verified-downloads),
SHA-256 `dff16153d2b959d78e0018bfc0a054bd4ba136b0a156021b03e4743bfa6af2d6`.
Pages are printed numbers. Add 12 for one-based PDF pages. I used the
layout text and inspected Figures 3–16 and 49–50 directly in the PDF.
These checks supersede provisional secondary-source judgments for these
procedures. The [MQ](mq.md) and [MMR](mmr.md) audits cover their coders.

## Bitmap conventions and combination

| Clause and page | Requirement and implementation | Evidence and disposition |
|---|---|---|
| 5.4–5.6, pp. 11–13, Figure 2 | Origin at top left, x rightwards, y downwards. [Bitmap](../../JBIG2/Bitmap.lean) packs MSB first with stride ⌈width/8⌉. [Spec.Bitmap](../../JBIG2Spec/Bitmap.lean) indexes rows, then columns. | Matches. `toSpec_get`, `toSpec_getI`, `toSpec_set`, `toSpec_setByte`. Zero outside is explicit for the templates below. Section 5.6 Note 1 leaves display polarity to applications. The project compares pixels with 1 as black. |
| 4.3, p. 11 and 7.4.1.5, p. 55 | In destination/source order 00, 01, 10, 11, the outputs for codes 0–4 are OR `0111`, AND `0001`, XOR `0110`, XNOR `1001`, REPLACE `0101`. | Matches all 20 entries in `CombOp.apply_table`. [CombOp.ofNat?_isSome_iff and decodeRegionFlags_ok](../../JBIG2/Region.lean) cover codes and reserved bits. Codes 5–7 and bits 4–7 set fail. |
| 6.4.5, p. 30, 6.6.5.2, p. 44 and 8.2, pp. 83–84 | [Bitmap.combine](../../JBIG2/Combine.lean) aligns and masks packed rows. Apply the operator inside the translated source rectangle, preserving the rest of the destination. | Matches [c5_combine and c5_frame](../../JBIG2Spec/CombineEquiv.lean). [Tests/Combine](../../Tests/Combine.lean) includes negative origins, empty bitmaps, arbitrary padding and unaligned edges. |
| 7.4.3.1.1, p. 60, 7.4.5.1.1, p. 71, 7.4.8.5, p. 78 and 8.2, pp. 83–84 | Text and page defaults use four codes via [CombOp.ofNat4](../../JBIG2/PageInfo.lean). Halftones allow all five. [PageState.regionOp and placeRegion](../../JBIG2/Page.lean) use the region's operator. | Matches for valid flags. [toSpec_placeRegion](../../JBIG2Spec/Decode/Page.lean) and [Tests/Page](../../Tests/Page.lean). Strict placement rejects an unauthorized override. Lenient placement accepts the region operator. Intermediate regions are stored without placement, so the page-default constraint is not checked there. A refinement of the page itself requires REPLACE independently of the page default. |

## Generic arithmetic decoding

Declarations below refer to [Spec.Generic](../../JBIG2Spec/Generic.lean) and
[Generic](../../JBIG2/Generic.lean). The matching fast paths use
`shapeOf`, `fastRow` and `generalRow`. [c6_generic_fast_rel and c6_decodeRegion](../../JBIG2Spec/GenericEquiv.lean)
cover the state simulation and checked region interface.
[c6_generic_roundTrip](../../JBIG2Spec/GenericRoundTrip.lean) requires
validated parameters, matching dimensions, a well-formed bitmap and
`SkipZero` for skipped pixels. [Generic.rowPairs](../../JBIG2Encode/Generic.lean)
encodes a toggle when row equality changes, omitting copied rows.

| Clause and page | Check | Disposition |
|---|---|---|
| 6.2.1–4, Tables 2–4, pp. 14–15 and 6.2.5.1–3, pp. 15–16 | `Params`, `validate`, `pixelAt`, `contextOf`, `rowLoop` and `pixelLoop` scan top to bottom, left to right. Off-image reads give zero. Each context selects a GB probability estimate. | Matches. `decode_dims`, `offsets_length`, `contextOf_lt`. Bit order may be chosen consistently. Moving a pixel changes its coordinates while retaining its bit. |
| 6.2.5.4, Figure 7, p. 17 and Table 5, p. 18 | [readAT and readATs](../../JBIG2/SegmentData.lean) read signed x then y bytes. `ATAdmissible` permits y < 0 or y = 0 and x < 0. Overlapping samples are legal and retain separate bit positions. | Matches. `rd_readATs` in [SegmentDataRoundTrip](../../JBIG2Spec/SegmentDataRoundTrip.lean), `validate_causal`, `nominalAT_ok`. The parser supplies the −128…127 bounds. Causality alone on an internal Int pair does not enforce byte bounds. |
| 6.2.5.5–7, pp. 18–20 | `ltpStep` starts from false and XORs SLTP once per row when enabled. Typical rows use `copyLoop` or `copyRow`, with zero above the first row. Otherwise `skipAt` marks pixels to set to zero without an MQ decision. | Matches step 3's branch order. Copying takes precedence over skip. Segment callers use TPGDON or USESKIP separately. [Tests/Generic](../../Tests/Generic.lean) exercises moved and nominal ATs, carried contexts and encoded bitmaps. |
| 7.4.6.1–4, Figures 47–51, Table 37, pp. 72–75 and E.3.7, p. 123 | `parseGenericRegionHeader` reads 17 region bytes, one flag byte, then 0/4/12/1 AT pairs for MMR, ordinary 0, extended 0 or templates 1–3. [decodeGenericSegment](../../JBIG2/GenericSegment.lean) selects the coder. `Generic.decodeRegion` checks size and resets MQ statistics with no skip mask. | Header sizes 18/26/42/20 match the enumerated fields. `parseGenericRegionHeader_ser`, [decodeGenericSegment_eq](../../JBIG2Spec/Decode/Regions.lean). Unknown length uses the final four-byte row count, rejected above declared height. See the flag findings below and the separate MMR framing review. |

The generic template positions below are the x intervals in reading order
for each y. They include nominal AT slots. The bit numbers give the positions
of A1, A2 and so on, starting at bit 0 for the least significant bit. SLTP
uses the fixed pattern even for moved or duplicate pixels.

| Figures | Template | y = −2 | y = −1 | y = 0 | AT bit numbers | Bits | SLTP hex |
|---|---|---|---|---|---|---:|---|
| 3(a), 8 | 0 | −2…2 | −3…3 | −4…−1 | 4, 10, 11, 15 | 16 | 9B25 |
| 3(b), 8 | extended 0 | −2…2 | −3…3 | −4…−1 | 1, 13, 9, 14, 12, 5, 2, 3, 11, 4, 15, 10 | 16 | 9B25 |
| 4, 9 | 1 | −1…2 | −2…3 | −3…−1 | 3 | 13 | 0795 |
| 5, 10 | 2 | −1…1 | −2…2 | −2…−1 | 2 | 10 | 00E5 |
| 6, 11 | 3 | — | −3…2 | −4…−1 | 4 | 10 | 0195 |

### EXTTEMPLATE findings

* **Field length.** Section 7.4.6.3 p. 73 says 32 bytes. Figure 50,
  the byte assignments 0–23 on pp. 73–74, Table 5 and Table 37 all
  give twelve signed pairs. Use **24 bytes**. There is no definition
  for eight additional bytes. [unknownAtBytes](../../JBIG2/File.lean)
  also uses 24. [Tests/SegmentData](../../Tests/SegmentData.lean) checks
  the resulting offset 42 and truncation after 23 AT bytes.
* **Internal calls.** Table 16 p. 37, Table 27 p. 46 and Table C.4 p. 104
  supply at most four ATs and omit EXTTEMPLATE. The `genericParams` in
  [SymbolDict](../../JBIG2Spec/SymbolDict.lean), [PatternDict](../../JBIG2Spec/PatternDict.lean)
  and [GrayScale](../../JBIG2Spec/GrayScale.lean) consistently use false.
  Table 27 directly derives A1 as (−HDPW, 0), potentially outside
  Figure 7 for widths above 128. This is a derived coordinate, so the
  implementation uses the specified difference without signed-byte wrap.
* **Unused bit preserved (`085ccbd`).** Section 6.1 p. 13 permits unused
  parameters to be unspecified. Table 2 note e p. 15 uses EXTTEMPLATE
  only for arithmetic coding with GBTEMPLATE zero. Section 7.4.6.2 p. 73
  reserves bits 5–7 and requires GBTEMPLATE zero for MMR. It imposes no
  zero requirement on unused bit 4. [GenericFlags](../../JBIG2/SegmentData.lean)
  stores the transmitted bit in `ext`. Its `effectiveExt` selects twelve
  AT pairs exactly for bytes `10` and `18` hex. The arithmetic bytes
  `12 14 16 1A 1C 1E` keep their single AT pair. With MMR, `11 19`
  have no AT pairs and both TPGDON and EXTTEMPLATE are ignored.
* **MMR restriction (`c6ebac3`).** There are 32 representable generic flag
  bytes. The raw parser and serializer preserve all 32. Both segment
  decoders call `GenericFlags.checkMMR` after the complete header and
  before reading the body or splitting an unknown-length row count.
  They admit 16 arithmetic and four MMR forms (`01 09 11 19`). Each
  of the other twelve MMR forms, including `03`, gives `malformed` at
  the flags byte, with its raw value in `a` and 7 in `b`. Reserved bits
  still fail earlier with detail 1.
* **File declaration.** D.4.2 p. 106 requires header bit 2 when any
  generic region uses twelve ATs. `parseFileHeader` records
  `FileHeader.extTemplates`. Neither mode enforces the implication
  across the file. A set bit does not require such a region. D.3 embedded
  streams have no such header. See the [file declaration tests](file.md#extended-templates)
  for active use and tolerances. [Table F.8](profile.md#profiles) requires
  the extended template for profile 8 and restricts ATs to y = −31…0.
  Its note limits profiles 1 and 2 to four adaptive pixels for 16-pixel
  templates. Neither decoder preset validates profile claims.

### Generic flag verification

`decodeGenericFlags_encode`, `decodeGenericFlags_ok` and
[`parseGenericRegionHeader_ser`](../../JBIG2Spec/SegmentDataRoundTrip.lean)
establish inversion for the raw header. `decodeGenericFlags_effective`
relates both bits to the original byte. For arithmetic headers,
[`Generic.Params.ofHeader_template`](../../JBIG2/Generic.lean) proves
the selected template exists with exactly the parsed AT count. The
[specification](../../JBIG2Spec/Decode/Regions.lean) and
[writer](../../JBIG2Encode/File.lean) use the same effective bit.
`decodeGenericSegment_eq` includes exact errors for both lengths.
The [C12 segment proof](../../JBIG2Spec/RoundTrip/GenericSegment.lean)
discharges the new guard for its arithmetic writer.

[Tests/SegmentData](../../Tests/SegmentData.lean) checks all 256 bytes
against independent AT lengths, `unknownAtBytes` and raw reserialization.
`genericFlagDispatch` uses a mixed 9 × 3 bitmap with both segment
lengths. It checks that changing unused bit 4 changes only the flags
byte and preserves all pixels on valid inputs. `embeddedMMR` checks
all 16 MMR forms in the fast and specification APIs with both presets.
A shifted reader with flags `1F` and no body verifies the original
stage and absolute offset even when no row count is available.
See the [corpus recheck](mmr.md#flag-and-corpus-recheck) for coverage.

## Generic refinement

[Spec.Refine](../../JBIG2Spec/Refine.lean) and [Refine](../../JBIG2/Refine.lean)
use the same validation. [c8_refine_fast_rel and c8_decodeRegion](../../JBIG2Spec/RefineEquiv.lean)
cover the two row paths. [c8_refine_roundTrip](../../JBIG2Spec/RefineRoundTrip.lean)
assumes valid parameters, bitmap well-formedness and matching dimensions. [Refine.rowTypical and rowPairs](../../JBIG2Encode/Refine.lean)
permit a typical row when each predictable pixel has its predicted value.

| Clause and page | Check | Disposition |
|---|---|---|
| 6.3.1–4, Tables 6–8, pp. 21–22 and 6.3.5.1–4, pp. 22–23 | `Template.offsets`, `refContext`, `contextOf` and `regionATOk` use the target at (x,y), reference at (x−DX,y−DY), zero beyond either bitmap. RA1 obeys Figure 7. RA2 may be anywhere in the signed-byte square of reference offsets. | Matches. `offsets_length`, `validate_causal`, `contextOf_lt_contextCount`. The four target bits are low, the nine or six reference bits high. |
| 6.3.5.5–6, pp. 23–24 | `ltpStep` XORs SLTP into initially false LTP. On a typical row `implicitAt` and `typicalValue` predict only a uniform 3×3 reference window, including the centre. Others require explicit MQ decisions. | Matches Figure 16. `window_tri` and [Tests/Refine](../../Tests/Refine.lean) supplement C8. |
| 7.4.7.1–5, Figures 52–54, Table 38, pp. 75–77 | `parseRefineRegionHeader` reads bit 0 for template, bit 1 for TPGRON, rejects bits 2–7, reads two AT pairs for template 0 and none for 1. `Refine.decodeRegion` resets contexts. | Matches. `parseRefineRegionHeader_ser` and [decodeRefineSegment_eq](../../JBIG2Spec/Decode/Regions.lean). Table 38 cites 7.4.6.2 for both flags. Figure 53 and 7.4.7.2 define them. |
| 7.3.1 pp. 53–54, 7.4.7.4–5 pp. 76–77 and 8.2 step 5 pp. 83–84 | [Control.refineReference and step](../../JBIG2/Decode.lean) select the previous intermediate region or page crop. [regionMismatch and decodeRefineSegment](../../JBIG2/RefineSegment.lean) check dimensions, position and operator for a referred region. | Strict uses zero displacement and requires REPLACE for page reference. Lenient skips those checks and uses referred minus current position on mismatches. References are consumed and intermediate outputs stored. See the page crop regression below. |

Figures 12 and 13 use the three neighbours above and one to the left in
the target. Template 0 replaces the upper left with RA1 and uses the full
reference 3×3 with RA2 in its upper left. Both nominal offsets are (−1,−1).
Template 1 uses reference x = 0 above, −1…1 on the centre row, and 0…1
below. Figures 14 and 15 have only the reference centre set. In Lean's
order this gives **0x100** (13 bits) and **0x080** (10 bits).
The p. 24 example gathers target bits first as high bits, giving 0x008
for template 1. That permutation is permitted. In Lean's order 0x040
would select the reference pixel to the right, contrary to Figure 15.

### Page reference before allocation

**Resolved in both modes (8.6r1).** Section 7.4.8.5 bit 2 (p. 78) and
8.2 steps 2–3 and 5c (p. 83) give untouched page pixels the page default.
`PageState.new` starts unknown-height pages with zero physical rows.
`Control.step` passes that bitmap to `pageArea` before `placeRegion`
calls `ensureRows`. Originally both decoders zero-filled unallocated rows
even where the logical page had default 1. C8
proves decoding given a reference and cannot establish its selection.

Reproduce with a striped page of width 2, unknown height, maximum stripe
size 1 and flags `06` (refinements allowed, default 1). The first region
is type 42 with no references, width 2, height 1 at (0,0), REPLACE,
refinement flags `01` (template 1, TPGR off) and MQ bytes `3F FF AC`.
End stripe at row 0, then end page. Compare a known-height page of height 1.

* Expected reference `11` selects contexts `0x0C0` then `0x180`. The first
  decoded pixel is zero, so the target neighbour contributes zero.
  Both contexts are fresh. The resulting pixels are **01**.
* The zero-filled crop produces reference `00`, reusing context 0 twice.
  The calculated pixels become **00**. From [Spec.MQ.initdec and decode](../../JBIG2Spec/MQ.lean),
  initial A = 0x8000, Chigh = 0x1FFF and Qe = 0x5601. After the first
  zero, A = 0xAC02 and Chigh = 0x3FFF. With fresh Qe = 0x5601 the
  second decision is 1. Reusing state 1 gives Qe = 0x3401 and decision 0.

At `c98e577` the [complete-file replay](page.md#complete-file-replay)
gives `01` at both heights in both modes. `Control.refineReference` requests
a default-one fill only for an unknown-height page with default one.
[pageArea_eq](../../JBIG2Spec/Decode/Regions.lean) relates the packed crop
to a pointwise specification that reads allocated pixels first and keeps
out-of-width samples zero. [refinementChecks](../../Tests/Page.lean)
also covers embedded decoding, default zero, partial overlap and clipping.

## Reproduce the template checks

Render printed pages 16–24 with `pdftoppm -f 28 -l 36 -scale-to 1200 -png docs/ITU-T_T_88__08_2018.pdf /tmp/t88-template`.
The following transcription uses X for fixed samples and hex digits 1–C
for adaptive slots. The row coordinates and masks come from the diagrams
and Table 5. The script compares every slot, each nominal coordinate and
each SLTP value with the Lean source at the revision above.

```sh
python3 -I - <<'PY'
import re
def source(name):
    return open('JBIG2Spec/'+name+'.lean').read()
g, r = source('Generic'), source('Refine')
def branch(src, fn, t):
    part = src.split('def '+fn+' :')[1].split('\n\n')[0]
    return part.split('| .'+t,1)[1].split('=>',1)[1].split('|',1)[0]
def literal(s):
    return [tuple(map(int,m)) for m in re.findall(r'⟨(-?\d+), (-?\d+)⟩',s)]
def check(src,t,grid,mask,ats):
    # Each row gives y, initial x, and labels for the samples.
    cells = []
    for y,x,row in grid:
        for j,s in enumerate(row):
            if s != 'X': assert ats[int(s,16)-1] == (x+j,y)
            cells.append((x+j,y) if s=='X' else 'off a'+str(int(s,16)))
    assert literal(branch(src,'nominalAT',t)) == ats
    actual = re.findall(r'\(-?\d+, -?\d+\)|off a\d+', branch(src,'offsets',t))
    assert list(map(str,cells[::-1])) == actual
    assert int(branch(src,'sltpContext',t),16)==int(mask,2)
    print(t,len(cells),hex(int(mask,2)))
check(g,'t0',[(-2,-2,'4XXX3'),(-1,-3,'2XXXXX1'),(0,-4,'XXXX')],
      '10011'+'0110010'+'0101',[(3,-1),(-3,-1),(2,-2),(-2,-2)])
check(g,'ext',[(-2,-2,'B4259'),(-1,-3,'C3XXX6A'),(0,-4,'871X')],
      '10011'+'0110010'+'0101',[(-2,0),(0,-2),(-2,-1),(-1,-2),(1,-2),(2,-1),
      (-3,0),(-4,0),(2,-2),(3,-1),(-2,-2),(-3,-1)])
check(g,'t1',[(-2,-1,'XXXX'),(-1,-2,'XXXXX1'),(0,-3,'XXX')],
      '0011'+'110010'+'101',[(3,-1)])
check(g,'t2',[(-2,-1,'XXX'),(-1,-2,'XXXX1'),(0,-2,'XX')],
      '001'+'11001'+'01',[(2,-1)])
check(g,'t3',[(-1,-3,'XXXXX1'),(0,-4,'XXXX')],'011001'+'0101',[(2,-1)])
# Refinement high bits come from the reference, then low bits from the output.
check(r,'t0',[(-1,-1,'2XX'),(0,-1,'XXX'),(1,-1,'XXX'),(-1,-1,'1XX'),(0,-1,'X')],
      '000010000'+'0000',[(-1,-1),(-1,-1)])
check(r,'t1',[(-1,0,'X'),(0,-1,'XXX'),(1,0,'XX'),(-1,-1,'XXX'),(0,-1,'X')],
      '001000'+'0000',[])
PY
```

All seven source comparisons passed again at `b9de296` (8.6m3d).
The colour
extension (6.2.7, pp. 20–21) is excluded. `decodeRegionFlags` rejects
colour with REPLACE as unsupported and other colour combinations as
malformed. Profile conformance, striping beyond reference selection and
payload coding outside these templates belong to their respective audits.
