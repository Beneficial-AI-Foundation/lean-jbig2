import JBIG2.Decode
import JBIG2Encode.File
import JBIG2Encode.SymbolDict

/-!
# Lossless reference page encoder (Plan.md §§4 C12, 5.3, 7 and 9)

T.88 6.4–5, 7.4.1–3, 7.4.6, 7.4.8–11, 8.2 and Annex D. The input is the decoder's
`Page`. Equality observes all metadata and all pixels (`Bitmap.toSpec`), ignoring
row padding as in C5. The body writer receives one full-page region and the pixels
it must paint. The same framing works for a dictionary followed by a text region.

A single region needs a single stripe on a striped page. Keep even an unknown
page height in the page information and transmit the actual last row separately.
Refuse inconsistent metadata, fields that would truncate, pages outside the given
limits and pixels that a mandatory combination operator cannot produce.
-/

namespace JBIG2.Encode

/-- Single-page sequential file (D.1) or self-contained PDF image stream (D.3). -/
inductive Format where
  | sequential
  | embedded
  deriving Repr, DecidableEq

/-- The region covers the whole raster. Use REPLACE if permitted (7.4.8.5). -/
def pageRegion (p : Page) : RegionInfo :=
  { width := p.bitmap.width, height := p.bitmap.height, x := 0, y := 0,
    op := if p.info.flags.opOverride then .replace else p.info.flags.defaultOp }

/-- Try a white source pixel first. For XOR on black and XNOR on white this
automatically complements the input. -/
def sourcePixel (op : CombOp) (fill target : Bool) : Bool :=
  op.apply fill false != target

/-- Source bitmap for page make-up (8.2). -/
def sourceBitmap (p : Page) : Spec.Bitmap :=
  Spec.Bitmap.ofFn p.bitmap.width p.bitmap.height fun x y =>
    sourcePixel (pageRegion p).op p.defaultPixel (p.bitmap.get x y)

/-- OR on black and AND on white can only produce the fill colour. When the
two outputs differ, every pixel is representable. -/
def canPaint (p : Page) : Bool :=
  let op := (pageRegion p).op
  let white := op.apply p.defaultPixel false
  white != op.apply p.defaultPixel true ||
    p.bitmap.toSpec.rows.all (fun row => row.all (· == white))

/-- Check the dimensions before traversing the bitmap. The real region height
must fit a known height field, even when the page height is unknown.
After painting, the full raster is buffered until emission. It must fit
both the retained and decoded byte limits. -/
def pageFits (L : Limits) (p : Page) : Bool :=
  let i := p.info
  let b := p.bitmap
  decide (0 < p.number ∧ p.number < 2^32 ∧ 1 ≤ L.maxPages ∧
    i.width = b.width ∧ 0 < b.width ∧ b.width < 2^32 ∧
    0 < b.height ∧ b.height < unknownPageHeight ∧
    (i.height = b.height ∨ (i.height = unknownPageHeight ∧ i.striped = true)) ∧
    i.xRes < 2^32 ∧ i.yRes < 2^32 ∧ i.maxStripe < 2^15 ∧
    (i.striped = true → b.height - 1 ≤ i.maxStripe) ∧
    p.defaultPixel = i.flags.defaultPixel ∧ i.flags.defaultOp ≠ .replace ∧
    b.width ≤ L.maxPageSide ∧ b.height ≤ L.maxPageSide ∧
    b.width * b.height ≤ L.maxPageArea ∧
    Control.packedBytes b.width b.height ≤ L.maxDecodedBytes ∧
    Control.packedBytes b.width b.height ≤ L.maxRetainedBytes)

/-- Complete the page after its region. PDF omits both end markers and the
file header. Check the segment count and known lengths before serialising. -/
def finishPage (L : Limits) (fmt : Format) (p : Page) (b : File.Builder) :
    Option ByteArray := do
  let b := if p.info.striped then
    (b.add .endOfStripe p.number (File.endOfStripeData (p.bitmap.height - 1))).2
    else b
  let b := match fmt with
    | .embedded => b
    | .sequential =>
      let b := (b.add .endOfPage p.number serialiseEndOfPage).2
      (b.add .endOfFile 0 serialiseEndOfFile).2
  guard (b.next ≤ L.maxSegments ∧ b.next ≤ 2^32)
  guard (b.segs.all fun s => decide (s.data.length < 0xFFFFFFFF ∧
    s.header.referred.length ≤ L.maxReferredSegments))
  return match fmt with
    | .sequential => b.file 1
    | .embedded => pack (b.segs.toList.map File.Seg.bytes).flatten

/-- A body appends the segments for one region of this page to a builder
already containing page information. Check body-specific limits here. -/
abbrev Body := Limits → Page → RegionInfo → Spec.Bitmap → File.Builder → Option File.Builder

/-- Frame a single page around a region writer, keeping the input association,
page information, default pixel and raster. -/
def encodeWith (body : Body) (L : Limits) (fmt : Format) (p : Page) :
    Option ByteArray := do
  guard (pageFits L p)
  guard (canPaint p)
  let b := (File.Builder.add {} .pageInfo p.number (File.pageInfoData p.info)).2
  let b ← body L p (pageRegion p) (sourceBitmap p) b
  finishPage L fmt p b

/-- MQ template 3 with the nominal adaptive pixel and no typical prediction. -/
def genericHeader (ri : RegionInfo) : GenericRegionHeader :=
  { region := ri, flags := { mmr := false, template := 3, tpgdon := false, ext := false },
    atPixels := Spec.Generic.Template.nominalAT .t3 }

/-- One immediate lossless generic region (type 39, 7.4.6). -/
def genericBody : Body := fun _ p ri src b =>
  some (b.add .immediateLosslessGeneric p.number (File.genericData (genericHeader ri) src)).2

/-- Encode a page as a lossless generic region. Decode with the same limits,
using `decodeFile` or `decodeEmbedded` with no globals, respectively. -/
def encodeGeneric (L : Limits) (fmt : Format) (p : Page) : Option ByteArray :=
  encodeWith genericBody L fmt p

/-! ## One dictionary and one text region

Use a single direct symbol for the whole source raster. This is a reference
construction for C12. It needs no segmentation heuristics or symbol matching.
The dictionary exports symbol 0 and the text region draws it once at (0, 0).
-/

/-- Arithmetic dictionary (7.4.2), template 3, without refinement or context reuse. -/
def dictionaryHeader : SymbolDictHeader :=
  { flags := { huff := false, refAgg := false, huffDH := 0, huffDW := 0,
               huffBMSize := false, huffAggInst := false, ctxUsed := false,
               ctxRetained := false, template := 3, rTemplate := 0 },
    atPixels := Spec.Generic.Template.nominalAT .t3, refAtPixels := [],
    numExSyms := 1, numNewSyms := 1 }

/-- The complete data part of the dictionary, including its 7.4.2 header. -/
def dictionaryData (src : Spec.Bitmap) : List UInt8 :=
  let params := Spec.SymbolDict.Params.ofHeader dictionaryHeader []
  serSymbolDictHeader dictionaryHeader ++
    SymbolDict.encodeArithBytes params (SymbolDict.planOfAll 0 [src])

/-- Arithmetic text region (7.4.3). OR on white copies the symbol into the region.
The external operator in `ri` controls subsequent combination with the page. -/
def textHeader (ri : RegionInfo) : TextRegionHeader :=
  { region := ri,
    flags := { huff := false, refine := false, logStrips := 0, refCorner := 1,
               transposed := false, combOp := .or, defPixel := false, dsOffset := 0,
               rTemplate := 0 },
    huffFlags := none, refAtPixels := [], numInstances := 1 }

/-- One top-left instance at the origin. The single symbol has a zero-bit ID. -/
def textData (ri : RegionInfo) (src : Spec.Bitmap) : List UInt8 :=
  let hd := textHeader ri
  let params := Spec.Text.Params.ofHeader hd [src] 0
  let plan : Text.Plan :=
    { dt0 := 1, strips := [{ dt := 1, insts := [{ s := 0, t := 0, id := 0 }] }] }
  serTextRegionHeader hd ++ Text.encodeArithBytes params plan

/-- Retain the dictionary (type 0) until the immediate lossless text region (type 7).
At storage time an unknown-height page still has an empty buffer. Charge dictionary
work against the data length of this segment alone, as in the decoder. -/
def symbolBody : Body := fun L p ri src b => do
  let bytes := Control.packedBytes ri.width ri.height
  let buffered := if p.info.height = unknownPageHeight then 0 else bytes
  guard (1 ≤ L.maxSymbolsPerDict ∧ 1 ≤ L.maxSymbolsTotal ∧ 1 ≤ L.maxTextInstances ∧
    ri.width ≤ L.maxSymbolSide ∧ ri.height ≤ L.maxSymbolSide ∧
    bytes + buffered ≤ L.maxRetainedBytes ∧ ri.width * ri.height ≤ L.maxWork)
  let data := dictionaryData src
  guard (ri.width * ri.height ≤ (L.forSegment data.length).maxWork)
  let (id, b) := b.add .symbolDict p.number data (retainSelf := true)
  return (b.add .immediateLosslessText p.number (textData ri src) (refs := [id])).2

/-- Encode one page via an arithmetic symbol dictionary and text region.
Both segments are local to the page, so embedded output needs no globals. -/
def encodeSymbols (L : Limits) (fmt : Format) (p : Page) : Option ByteArray :=
  encodeWith symbolBody L fmt p

end JBIG2.Encode
