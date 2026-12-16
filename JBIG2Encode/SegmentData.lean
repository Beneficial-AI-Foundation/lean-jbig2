import JBIG2.SegmentData

/-!
# Serialisers for the region information field and the fixed-layout data headers

Plan.md §5.3 (reference encoder: tests and proofs only) and §4 (Phase 1 exit: parse ∘ serialise
round trips for the fixed-layout data headers); task 1.7b. The inverse of the parsers of
`JBIG2/Region.lean` (`parseRegionInfo`) and `JBIG2/SegmentData.lean` (task 1.5):

| Serialiser | Parser | T.88 clause |
|---|---|---|
| `serRegionInfo` | `parseRegionInfo` | 7.4.1 |
| `serSymbolDictHeader` | `parseSymbolDictHeader` | 7.4.2.1 |
| `serTextRegionHeader` | `parseTextRegionHeader` (fixed part) | 7.4.3.1.1–7.4.3.1.4 |
| `serPatternDictHeader` | `parsePatternDictHeader` | 7.4.4.1 |
| `serHalftoneHeader` | `parseHalftoneHeader` | 7.4.5.1 |
| `serGenericRegionHeader` | `parseGenericRegionHeader` (incl. EXTTEMPLATE, Amd 2) | 7.4.6.1–7.4.6.3 |
| `serRefineRegionHeader` | `parseRefineRegionHeader` | 7.4.7.1–7.4.7.3 |
| `serCodeTableHeader` | `parseCodeTableHeader` | 7.4.13, B.2.1–B.2.3 |

The flag fields reuse the encoders of `JBIG2/SegmentData.lean` (`SymbolDictFlags.encode`,
`TextFlags.encode`, …); multi-byte fields use `be16`/`be32`/`beI32` of `JBIG2/Bytes.lean`; AT
pixels are two two's complement bytes (`fromSigned8`). The well-formedness predicates `…WF`
below state what a record must satisfy for its serialisation to parse back to it (field widths,
the number of AT pixels the flags announce, Huffman flags present exactly when SBHUFF = 1);
the flag-level predicates (`SymbolDictFlags.WF`, …) are those of `JBIG2/SegmentData.lean`.
The round-trip theorems are in `JBIG2Spec/SegmentDataRoundTrip.lean`.
-/

namespace JBIG2.Encode

open JBIG2

/-! ## Region segment information field (7.4.1) -/

/-- The 17 bytes of a region segment information field: width, height, X and Y location
(big-endian 32-bit) and the flags byte holding the external combination operator. -/
def serRegionInfo (ri : RegionInfo) : List UInt8 :=
  be32 ri.width ++ be32 ri.height ++ be32 ri.x ++ be32 ri.y ++ [UInt8.ofNat ri.op.toNat]

/-- A region information field is well formed when its four sizes and locations fit in 32
bits. -/
def RegionInfoWF (ri : RegionInfo) : Prop :=
  ri.width < 4294967296 ∧ ri.height < 4294967296 ∧ ri.x < 4294967296 ∧ ri.y < 4294967296

/-! ## Adaptive-template pixels -/

/-- One AT pixel: its X then Y offset as two's complement bytes. -/
def serAT (p : ATPixel) : List UInt8 :=
  [UInt8.ofNat (fromSigned8 p.x), UInt8.ofNat (fromSigned8 p.y)]

/-- A list of AT pixels, in order. -/
def serATs : List ATPixel → List UInt8
  | [] => []
  | p :: ps => serAT p ++ serATs ps

/-- `n` AT pixels, each with signed-byte offsets. -/
def ATsWF (n : Nat) (ps : List ATPixel) : Prop := ps.length = n ∧ ∀ p ∈ ps, p.WF

/-! ## Symbol dictionary (7.4.2.1) -/

/-- Symbol dictionary data header: flags (16 bits), AT pixels, refinement AT pixels,
SDNUMEXSYMS and SDNUMNEWSYMS (32 bits each). -/
def serSymbolDictHeader (hd : SymbolDictHeader) : List UInt8 :=
  be16 hd.flags.encode ++ serATs hd.atPixels ++ serATs hd.refAtPixels ++ be32 hd.numExSyms ++
    be32 hd.numNewSyms

/-- Well-formed symbol dictionary header: well-formed flags, the announced numbers of AT and
refinement AT pixels, and 32-bit symbol counts. -/
def SymbolDictHeaderWF (hd : SymbolDictHeader) : Prop :=
  hd.flags.WF ∧ ATsWF hd.flags.atCount hd.atPixels ∧ ATsWF hd.flags.refAtCount hd.refAtPixels ∧
    hd.numExSyms < 4294967296 ∧ hd.numNewSyms < 4294967296

/-! ## Text region, fixed part (7.4.3.1.1–7.4.3.1.4) -/

/-- The Huffman flags field if present (2 bytes), else nothing. -/
def serTextHuff : Option TextHuffFlags → List UInt8
  | some hf => be16 hf.encode
  | none => []

/-- Fixed part of a text region data header: region information, flags, Huffman flags (if
SBHUFF = 1), refinement AT pixels and SBNUMINSTANCES. -/
def serTextRegionHeader (hd : TextRegionHeader) : List UInt8 :=
  serRegionInfo hd.region ++ be16 hd.flags.encode ++ serTextHuff hd.huffFlags ++
    serATs hd.refAtPixels ++ be32 hd.numInstances

/-- Huffman flags present exactly when SBHUFF = 1, and well formed. -/
def TextHuffWF (huff : Bool) (o : Option TextHuffFlags) : Prop :=
  match o with
  | some hf => huff = true ∧ hf.WF
  | none => huff = false

/-- Well-formed text region header (fixed part). -/
def TextRegionHeaderWF (hd : TextRegionHeader) : Prop :=
  RegionInfoWF hd.region ∧ hd.flags.WF ∧ TextHuffWF hd.flags.huff hd.huffFlags ∧
    ATsWF hd.flags.refAtCount hd.refAtPixels ∧ hd.numInstances < 4294967296

/-! ## Pattern dictionary (7.4.4.1) -/

/-- Pattern dictionary data header: flags byte, HDPW, HDPH (one byte each) and GRAYMAX
(32 bits). Well-formedness is `PatternDictHeader.WF`. -/
def serPatternDictHeader (hd : PatternDictHeader) : List UInt8 :=
  [UInt8.ofNat hd.encodeFlags, UInt8.ofNat hd.width, UInt8.ofNat hd.height] ++ be32 hd.grayMax

/-! ## Halftone region (7.4.5.1) -/

/-- Halftone region data header: region information, flags byte, HGW, HGH (32 bits), HGX, HGY
(signed 32 bits), HRX, HRY (16 bits). -/
def serHalftoneHeader (hd : HalftoneHeader) : List UInt8 :=
  serRegionInfo hd.region ++ [UInt8.ofNat hd.flags.encode] ++ be32 hd.gridWidth ++
    be32 hd.gridHeight ++ beI32 hd.gridX ++ beI32 hd.gridY ++ be16 hd.vecX ++ be16 hd.vecY

/-- Well-formed halftone header: every field within its width. -/
def HalftoneHeaderWF (hd : HalftoneHeader) : Prop :=
  RegionInfoWF hd.region ∧ hd.flags.WF ∧ hd.gridWidth < 4294967296 ∧
    hd.gridHeight < 4294967296 ∧ -2147483648 ≤ hd.gridX ∧ hd.gridX < 2147483648 ∧
    -2147483648 ≤ hd.gridY ∧ hd.gridY < 2147483648 ∧ hd.vecX < 65536 ∧ hd.vecY < 65536

/-! ## Generic region (7.4.6.1–7.4.6.3) -/

/-- Generic region data header: region information, flags byte, AT pixels (none, 1, 4 or the
12 of the extended template). -/
def serGenericRegionHeader (hd : GenericRegionHeader) : List UInt8 :=
  serRegionInfo hd.region ++ [UInt8.ofNat hd.flags.encode] ++ serATs hd.atPixels

/-- Well-formed generic region header. -/
def GenericRegionHeaderWF (hd : GenericRegionHeader) : Prop :=
  RegionInfoWF hd.region ∧ hd.flags.WF ∧ ATsWF hd.flags.atCount hd.atPixels

/-! ## Generic refinement region (7.4.7.1–7.4.7.3) -/

/-- Generic refinement region data header: region information, flags byte, AT pixels (2 or
none). -/
def serRefineRegionHeader (hd : RefineRegionHeader) : List UInt8 :=
  serRegionInfo hd.region ++ [UInt8.ofNat hd.flags.encode] ++ serATs hd.atPixels

/-- Well-formed generic refinement region header. -/
def RefineRegionHeaderWF (hd : RefineRegionHeader) : Prop :=
  RegionInfoWF hd.region ∧ hd.flags.WF ∧ ATsWF hd.flags.atCount hd.atPixels

/-! ## Code table (7.4.13, B.2.1–B.2.3) -/

/-- Code table header: flags byte, HTLOW and HTHIGH (signed 32 bits). Well-formedness is
`CodeTableHeader.WF`. -/
def serCodeTableHeader (hd : CodeTableHeader) : List UInt8 :=
  [UInt8.ofNat hd.encodeFlags] ++ beI32 hd.low ++ beI32 hd.high

end JBIG2.Encode
