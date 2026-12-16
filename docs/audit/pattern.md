# Pattern dictionaries, halftones and gray-scale planes

Originally checked revision `df67c59e71f21af97c1489b75831c9d323174257` against
[T.88 (08/2018)](../standard.md#11-verified-downloads), printed page numbers
(PDF page = printed page + 12). Both findings are resolved in the
specification and fast decoder. Every MMR plane requires EOFB
(`b6730b2`). Segment dispatch enforces the MMR flag combinations
(`f7eab9d`). At `b9de296` the figure and flag checks below reproduced
their results. See the [corpus recheck](mmr.md#flag-and-corpus-recheck).

## Segment syntax and dispatch

The parsers are shared. See [Region](../../JBIG2/Region.lean),
[SegmentData](../../JBIG2/SegmentData.lean), [Structure](../../JBIG2/Structure.lean),
[Decode](../../JBIG2/Decode.lean), [segment wrappers](../../JBIG2/HalftoneSegment.lean)
and [checked specification](../../JBIG2Spec/Decode/Halftone.lean).
Header test names refer to [Tests/SegmentData](../../Tests/SegmentData.lean).

| Clause and printed pages | Requirement and implementation | Evidence and disposition |
|---|---|---|
| 7.3–7.3.2, 52–54, 7.4.5, 70, 8.2, 83–84 | Type 16 refers to nothing and may be global or page-local. Types 20, 22 and 23 require a page and exactly one 16 on that page or global. All use the same payload. Store 20 as an intermediate result and place 22 and 23 on the page. | Matches `mayRefer`, `refCountOk`, `SegmentType.needsPage`, `checkRefPages`, `referredPatterns`, `step`. [Tests/Structure](../../Tests/Structure.lean) covers wrong types and zero, one and two references. [GeneratedHalftone](../../Tests/GeneratedHalftone.lean) exercises composition. General retention and page rules belong to the control audit. |
| 7.4.4.1, 69, Figs 41–42 | 7 bytes. At offset 0, HDMMR bit 0 (0 arithmetic, 1 MMR), HDTEMPLATE bits 1–2, reserved bits 3–7 zero. HDTEMPLATE must be zero with MMR. | `decodePatternFlags` matches extraction and reserved checks. `decodePatternFlags_encode` preserves raw flags. `PatternDictHeader.checkMMR` enforces HDTEMPLATE at dispatch. |
| 7.4.4.1.2–4, 69 | HDPW and HDPH at offsets 1 and 2 are positive unsigned bytes. GRAYMAX at 3 is unsigned 32-bit, one less than pattern count. | Matches `parsePatternDictHeader`, `checkPatternSide`, `parsePatternDictHeader_spec` and `runPattern` zero-side, truncation and reader position cases. |
| 7.4.1, 54–55, 7.4.5.1, 70, Figs 30–31, 43 | Start with four unsigned 32-bit fields (width, height, page X, page Y) then external operator bits 0–2, colour bit 3, reserved high nibble zero. | Bilevel fields match `parseRegionInfo`, `decodeRegionFlags`, `parseRegionInfo_spec`. Colour excluded, `runHalftone` checks unsupported colour. Page position is independent of grid origin. |
| 7.4.5.1.1, 70–71, Fig. 44 | Byte 17 has HMMR bit 0, HTEMPLATE 1–2, HENABLESKIP 3. Both latter fields must be zero for MMR. HCOMBOP 4–6 selects OR, AND, XOR, XNOR or REPLACE in order 0–4. HDEFPIXEL 7 sets every initial region pixel. | `decodeHalftoneFlags`, `CombOp.ofNat?` match extraction and reject operators 5–7. `decodeHalftoneFlags_ok` and `decodeHalftoneFlags_encode` cover wire syntax. `HalftoneFlags.checkMMR` enforces HTEMPLATE and HENABLESKIP at dispatch. |
| 7.4.5.1.2–3, 71–72, Figs 45–46 | Offsets 18, 22 hold unsigned 32-bit HGW, HGH. Offsets 26, 30 hold signed 32-bit HGX, HGY. Offsets 34, 36 hold unsigned 16-bit HRX, HRY. Last four fields use 1/256 pixel. | Matches `parseHalftoneHeader`, `parseHalftoneHeader_spec` (38 bytes), `runHalftone` negative origin, maximal unsigned vector component and truncated vector. No explicit positivity rule here for grid dimensions. |
| 7.4.4.2, 69–70, Table 35, 7.4.5.2, 72, Table 36, E.3.7, 123 | Start each arithmetic segment with zero index and MPS statistics. Forward all five dictionary fields. Region dimensions give HBW/HBH, flags and grid supply corresponding fields, one dictionary gives HNUMPATS, HPATS, HPW and HPH. | Matches `Spec.PatternDict.Params.ofHeader`, `Generic.decodeFresh`, `Spec.Halftone.Params.ofHeader`, `GrayScale.codedPlanes`. Fast code takes dimensions from pattern zero, justified by `patternDict_decodeRegion_dims` and `paramsOf_eq`. See `decodePatternDictSegment_eq`, `decodeHalftoneSegment_eq` and [MQ audit](mq.md). |

## Procedure review

Declarations below refer to [Spec.PatternDict](../../JBIG2Spec/PatternDict.lean),
[Spec.Halftone](../../JBIG2Spec/Halftone.lean) and
[Spec.GrayScale](../../JBIG2Spec/GrayScale.lean). Evidence includes
[C10](../../JBIG2Spec/HalftoneEquiv.lean), [round trips](../../JBIG2Spec/HalftoneRoundTrip.lean)
and [Tests/Halftone](../../Tests/Halftone.lean).

| Clause and printed pages | Requirement and implementation | Evidence and disposition |
|---|---|---|
| 6.7.1–5, 44–46, Tables 24–27 | Widen the byte dimensions into unsigned procedure parameters. Decode one BHDC of width (GRAYMAX + 1) × HDPW and height HDPH. GRAY ascends from zero through GRAYMAX. BP for each HDPATS entry takes all rows and HDPW columns starting at GRAY × HDPW. | Matches `Params.count`, `collectiveWidth`, `collective`, `cut`, `decode`, `get_cut`, `decode_length`, `decode_dims`, `patternDict_roundTrip`. Read HPH in step 4(a) as HDPH per BP in Table 26 and height in step 1. H.7–8 checked below. |
| 6.7.5, 45–46, Table 27, 6.2.5.4, 17, Fig. 7 | Arithmetic uses HDTEMPLATE, no typical prediction, skip or extended template. A1 = (−HDPW, 0), plus (−3, −1), (2, −2), (−2, −2) for template 0 only. | `atPixels`, `genericParams`, `genericParams_valid` match Table 27. **Interpretation** for HDPW 129–255 below. `dictChecks` covers wide patterns. |
| 6.2.6, 20, 6.7.5, 45–46 | HDMMR uses one byte-bounded block, black = 1. EOFB optional. | Matches `collective`, `collective_rel`, `dictRoundTrip`. See [MMR audit](mmr.md). |
| 6.6.1–5, 41–42, Tables 20–22, Table 23 on 44 | HTREG starts filled with HDEFPIXEL at HBW × HBH. HBPP = ceil(log₂ HNUMPATS). GI holds HGW × HGH unsigned HBPP-bit indices. Pass HMMR, grid dimensions, HBPP, HENABLESKIP, optional HSKIP and arithmetic HTEMPLATE to Annex C. | Matches `decode`, `grayParams`, `GrayScale.ceilLog2`, `grayParams_toSpec`, `decode_dims`. Allocating the fill after GI has no effect on rendering. `htChecks` covers both fill values and all five operators. |
| 6.6.5.1–2, 42–44, Fig. 26 | With row m = mg and column n = ng, floor-divide HGX + m·HRY + n·HRX and HGY + m·HRX − n·HRY by 256. If enabled, mark HSKIP[n,m] exactly when x + HPW ≤ 0, x ≥ HBW, y + HPH ≤ 0 or y ≥ HBH. | `cellX`, `cellY`, `outside`, `skipMask` match both equations, including negative fractions. `not_outside`, `skipMask_toSpec`, `rowParams` guard for touching edges. Figure discrepancy below. |
| 6.6.5.2, 44 | Ascending m outer, ascending n inner. Place HPATS[GI[n,m]] by upper left, clipping outside pixels. Apply HCOMBOP to the current destination for each pattern in sequence. | Matches `renderRows`, `renderRow`, `Bitmap.combine`, `renderRows_rel`, `c10_decodeRegions`, `halftone_roundTrip`. Missing pattern rejects (see below). |
| C.1–4, 103, Tables C.1–3 | GSMMR and GSUSESKIP are bits, GSTEMPLATE two bits, GSBPP six bits, GSW/GSH unsigned 32-bit. GSKIP when used and each of GSBPP planes have grid dimensions. GSVALS has one value per cell. | Matches `GrayScale.Params` as populated by `grayParams`. Derived bpp ≤ 32 from a four-byte GRAYMAX. `codedPlanes_length`, `decode_dims`, `decode_lt`. Internal Nat parameters need the segment caller for wire bounds. |
| C.5, 103–104, Table C.4 | Generic decode each plane at GSW × GSH. For arithmetic use GSTEMPLATE, TPGDON off, GSUSESKIP/GSKIP, A1 = (3, −1) for 0/1 or (2, −1) for 2/3. Other ATs as in Table 27 for template 0. | Matches `genericParams`, `atPixels_eq_nominal`, `arithPlanes`, `arithPlanes_rel`. Carry one MQ stream and contexts across planes. Skip decisions are reused for every plane. |
| C.5, 104, 6.2.6, 20 | GSMMR needs EOFB on **every** plane, including the final one, then alignment to a whole byte. | Corrected at `b6730b2`. `mmrPlanes_rel` now requires the marker. `mmrPlanes_encode` covers valid output. |
| C.5 steps 1–4, 103–104 | Keep MSB, descend from J = GSBPP − 2 to zero, XOR each coded plane with the **reconstructed** next higher plane, sum bits weighted by 2^J. | Matches `ungray`, `xorPlane`, `values`, `value`. Decode all coded planes first since reconstruction cannot feed back into entropy decoding. List recursion implements signed J termination. `ungray_toSpec`, `value_eq`, `grayScale_roundTrip`, H.9–10 below. |

## Findings and boundaries

**F. Forbidden MMR combinations (8.6m3c).** Table 20 marks some
procedure inputs unused. The segment clauses nevertheless require zero
values for these fields with MMR. Both segment decoders check them
immediately after raw header parsing, before the pattern or grid limits
and body reads. A forbidden combination gives `malformed` at the absolute
flags offset with the reader's stage, raw byte in `a` and 7 in `b`.
The following enumeration distinguishes representable bytes, admitted
combinations and rejected combinations.

```python
for pattern in (True, False):
    accepted = [f for f in range(256) if (f < 8 if pattern else (f >> 4) % 8 < 5)]
    bad = [f for f in accepted if f & 1 and f & (6 if pattern else 14)]
    print(len(accepted), len(accepted) - len(bad), len(bad))
```

Observed `8 5 3` and `160 90 70`. For patterns, all four arithmetic
templates and the single MMR form pass. For halftones, each of five
operators and two fill values allows eight arithmetic combinations
and one MMR combination. The [segment emitters](../../JBIG2Encode/Halftone.lean)
serialize the caller's fields, preserving test data such as `05` (MMR
pattern with template 2) and `CB` (MMR halftone with template 1 and
skip). Both still parse and both fail at dispatch. Their arithmetic
counterparts `04` and `CA` pass. Halftone `03` and `09` isolate the two
forbidden fields. All bytes here are hexadecimal.

`runPattern` and `runHalftone` check all 8 and 160 representable bytes
with `embeddedHalftone` in both public presets and both decoders.
The fixture selects a black one-pixel pattern and verifies the result
for each combination operator and initial pixel, or the exact diagnostic.
[GeneratedHalftone](../../Tests/GeneratedHalftone.lean) clears the
forbidden fields on MMR input. The [header proofs](../../JBIG2Spec/SegmentDataRoundTrip.lean)
`parsePatternDictHeader_ser` and `parseHalftoneHeader_ser` still cover
raw syntax. The segment equivalence proofs above include the new errors.
[`meteredPatterns_eq`](../../JBIG2Spec/Resources/Patterns.lean) and
[`halftone_bound`](../../JBIG2Spec/Resources/Halftone.lean) account for
early exits within the fixed header cost.

**M. Plane framing (8.6m2c).** Both `GrayScale.mmrPlanes` implementations
and the diagnostic `mmrPlanesE` now use `Mmr.decodeTerminated`. For a 1 × 1 white plane
the vertical-zero code is a single one bit. Byte 80 hex alone pads that
bit without a marker. A terminated plane is `80 08 00 80` hex. Tests cover
omissions at all positions. Dictionary termination remains optional. See [finding 2](mmr.md).

**Printed ambiguities and choices.**

- Figure 26 on p. 43 labels the row neighbor with HGY − HRX. The drawing
  points downward and both equations use HGY + HRX for m = 1, n = 0.
  With zero origin, HRX = 1024 and HRY = 0, H.1 p. 141 explicitly puts
  that neighbor at (0, 4). Follow the equations. Table 22 lists signed
  32-bit coordinates. Lean uses unbounded Int without wrapping oversized
  products or coordinates. No wrap rule appears in the placement steps.
- Figure 7 ends at −128. Table 27 can derive −255 from a valid width byte.
  Follow the procedure-specific formula as an exact negative offset.
  `atPixels_admissible` establishes causal access, without proving Figure 7
  membership for these widths. There is no signed AT byte in Figure 41.
- A single pattern gives HBPP = 0. C.5 step 1 would index −1. The implementation
  decodes zero planes and uses the empty sum 0, the sole possible index.
  At the opposite extreme GRAYMAX = 2³² − 1 yields 2³² patterns, beyond
  Table 20's 32-bit count. Count and collective width use Nat and configured
  limits, with no truncation. `regionChecks` covers resource checks.
- For three patterns two bits can name value 3. Clause 6.6.5.2 supplies no
  replacement for a missing entry. The spec returns none, the fast decoder
  reports malformed detail 3. See the `renderRows` guard in Spec.Halftone.
  A dictionary with no entries cannot arise from the count formula.
- **Strict and lenient** share the flag checks, framing and payload choices.
  `DecodeOptions.lenient` can tolerate dead references and external page
  operator differences in surrounding control. It supplies no alternate
  internal HCOMBOP, gray index, template or plane policy. The [profile review](profile.md)
  covers profile constraints and unsupported colour. The notes on grid choice,
  interpreting gray values, optimized drawing and progressive display in
  6.6 are informative. No density ordering or progressive output is required.

## Independent figure check

Annex H.1 pp. 139–142 is informative. Sample black as 1 at cell centers
in Figures H.7–11. H.7 gives sixteen 4 × 4 cuts. The printed tables on
p. 141 give index x + y and location (4x, 4y) on the 8 × 9 grid. Derive
the expected raw planes from Gray coding and the reconstructed planes
from ordinary binary. Compare the tiled cuts and the packed test fixture
independently with H.11. Run from the repository root with Poppler installed.

```python
from subprocess import check_output
from pathlib import Path
import re
def page(n):
    _, dims, _, data = check_output(["pdftoppm","-gray","-r","79","-f",str(n+12),
        "-singlefile","docs/ITU-T_T_88__08_2018.pdf"]).split(b"\n",3)
    w = int(dims.split()[0])
    return lambda x,y: int(data[round(y)*w+round(x)] < 128)
p,q,r,s = map(page,range(139,143))
def grid(f,x,y,i,j):
    return f(x+7.8*i,y+7.8*j)
def pat(k,i,j):
    return grid(p,81,118,k*4+i,j)
print(sum(pat(k,i,j)!=grid(p,[241,288,335,381][k%4],[279,318,357,396][k//4],i,j)
          for k in range(16) for i in range(4) for j in range(4)))
for f,xs,y,gray in [(q,[154,232,309,387],631,True),(r,[156,234,312,389],93,False)]:
    print(sum(grid(f,x,y,i,j)!=(((i+j)^((i+j)>>1 if gray else 0))>>(3-k)&1)
              for k,x in enumerate(xs) for i in range(8) for j in range(9)))
src=Path("Tests/Halftone.lean").read_text().split("def annexHRegion")[1].split("/--")[0]
expected=bytes.fromhex("".join(re.findall('"([0-9a-f]+)"',src)))
img=[grid(s,206,186,i,j) for j in range(36) for i in range(32)]
print(sum(img[32*j+i]!=pat(i//4+j//4,i%4,j%4) for j in range(36) for i in range(32)))
print(len(expected),sum(b!=(expected[t//8]>>(7-t%8)&1) for t,b in enumerate(img)))
```

Observed output was `0`, `0`, `0`, `0`, `144 0` on successive lines.
All 256 pattern pixels, 288 coded bits, 288 reconstructed bits and 1,152
rendered pixels matched. The 144-byte `annexHRegion` fixture used by
`annexHChecks` also matched every output pixel. For whole pages see the
[Annex H audit](../annex-h-audit.md).
