import JBIG2Spec.RoundTrip.Framing
import JBIG2Spec.RoundTrip.PageInfo

/-!
# The wire shape of successful reference encodings (Plan §§4 C12, 5.3)

T.88 7.2, 7.4.2–3, 7.4.6, 7.4.8–11, Annex D.1 and D.3. Each body starts
immediately after page information (segment zero). The trailer records the
last stripe row when applicable and the two explicit ends for standalone files.
-/

namespace JBIG2.Encode.RoundTrip

/-- Segment 1 of a generic page, the only region. -/
def genericSeg (p : Page) : File.Seg :=
  let data := File.genericData (genericHeader (pageRegion p)) (sourceBitmap p)
  ⟨File.mkHeader 1 .immediateLosslessGeneric p.number [] false [] (some data.length), data⟩

/-- Segment 1 of a symbol page, retained for the text region. -/
def dictionarySeg (p : Page) : File.Seg :=
  let data := dictionaryData (sourceBitmap p)
  ⟨File.mkHeader 1 .symbolDict p.number [] true [] (some data.length), data⟩

/-- Segment 2 of a symbol page, referring only to dictionary 1. -/
def textSeg (p : Page) : File.Seg :=
  let data := textData (pageRegion p) (sourceBitmap p)
  ⟨File.mkHeader 2 .immediateLosslessText p.number [1] false [] (some data.length), data⟩

/-- The end of the sole stripe, with the inclusive last raster row. -/
def endOfStripeSeg (p : Page) (n : Nat) : File.Seg :=
  let data := File.endOfStripeData (p.bitmap.height - 1)
  ⟨File.mkHeader n .endOfStripe p.number [] false [] (some data.length), data⟩

/-- Standalone page terminator with the original page association. -/
def endOfPageSeg (p : Page) (n : Nat) : File.Seg :=
  ⟨File.mkHeader n .endOfPage p.number [] false [] (some 0), serialiseEndOfPage⟩

/-- Standalone file terminator with association zero. -/
def endOfFileSeg (n : Nat) : File.Seg :=
  ⟨File.mkHeader n .endOfFile 0 [] false [] (some 0), serialiseEndOfFile⟩

/-- The two standalone terminators, omitted in the embedded format. -/
def endSegs (fmt : Format) (p : Page) (n : Nat) : List File.Seg :=
  match fmt with
  | .embedded => []
  | .sequential => [endOfPageSeg p n, endOfFileSeg (n + 1)]

/-- All segments after the region, numbered from `n`. -/
def trailers (fmt : Format) (p : Page) (n : Nat) : List File.Seg :=
  if p.info.striped then endOfStripeSeg p n :: endSegs fmt p (n + 1) else endSegs fmt p n

/-- Complete generic page in wire order. -/
def genericSegs (fmt : Format) (p : Page) : List File.Seg :=
  pageInfoSeg p :: genericSeg p :: trailers fmt p 2

/-- Complete symbol page in wire order. -/
def symbolSegs (fmt : Format) (p : Page) : List File.Seg :=
  pageInfoSeg p :: dictionarySeg p :: textSeg p :: trailers fmt p 3

/-- One sequential page with a file header, or the same segment framing for PDF. -/
def writerBytes (fmt : Format) (segs : List File.Seg) : ByteArray :=
  match fmt with
  | .sequential => pack (File.sequentialFile ⟨.sequential, false, some 1, false⟩ segs)
  | .embedded => pack (segs.map File.Seg.bytes).flatten

/-- All common guards and the exact emitted bytes for the given list. -/
structure Encoded (L : Limits) (fmt : Format) (p : Page) (segs : List File.Seg)
    (out : ByteArray) : Prop where
  /-- The page passes all dimension and metadata checks. -/
  fits : pageFits L p = true
  /-- The allowed operator can reproduce the raster. -/
  paint : canPaint p = true
  /-- The segment count is within the decoder budget. -/
  count : segs.length ≤ L.maxSegments
  /-- Zero-based segment numbers fit in 32 bits. -/
  numbers : segs.length ≤ 2^32
  /-- Every data length is known and the reference count is in budget. -/
  bounds : ∀ s ∈ segs, s.data.length < 0xFFFFFFFF ∧
    s.header.referred.length ≤ L.maxReferredSegments
  /-- The exact serialization, including the format-specific header. -/
  bytes : out = writerBytes fmt segs

/-- Additional checks made by the dictionary and text writer. -/
structure SymbolGuards (L : Limits) (p : Page) : Prop where
  /-- One symbol in this dictionary. -/
  perDict : 1 ≤ L.maxSymbolsPerDict
  /-- One symbol in the stream. -/
  total : 1 ≤ L.maxSymbolsTotal
  /-- The symbol is drawn once. -/
  instances : 1 ≤ L.maxTextInstances
  /-- Width of the symbol. -/
  width : p.bitmap.width ≤ L.maxSymbolSide
  /-- Height of the symbol. -/
  height : p.bitmap.height ≤ L.maxSymbolSide
  /-- A known-height page already has a buffer at dictionary storage time. -/
  retained : let n := Control.packedBytes p.bitmap.width p.bitmap.height
    n + (if p.info.height = unknownPageHeight then 0 else n) ≤ L.maxRetainedBytes
  /-- Raster work fits the whole-stream limit. -/
  work : p.bitmap.width * p.bitmap.height ≤ L.maxWork
  /-- Dictionary work fits the budget for its actual encoded data length. -/
  dictionaryWork : p.bitmap.width * p.bitmap.height ≤
    (L.forSegment (dictionaryData (sourceBitmap p)).length).maxWork

variable {L : Limits} {fmt : Format} {p : Page} {out : ByteArray}

private theorem guard_some {P : Prop} [Decidable P] {u : Unit} (h : guard P = some u) : P := by
  unfold guard at h
  split at h
  · assumption
  · cases h

private def checkedBytes (L : Limits) (fmt : Format) (segs : List File.Seg) : Option ByteArray := do
  guard (segs.length ≤ L.maxSegments ∧ segs.length ≤ 2^32)
  guard (segs.toArray.all fun s => decide (s.data.length < 0xFFFFFFFF ∧
    s.header.referred.length ≤ L.maxReferredSegments))
  return writerBytes fmt segs

private theorem checkedBytes_ok {segs : List File.Seg}
    (fits : pageFits L p = true) (paint : canPaint p = true)
    (h : checkedBytes L fmt segs = some out) : Encoded L fmt p segs out := by
  simp only [checkedBytes, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨_, hc, _, hb, he⟩ := h
  obtain ⟨count, nums⟩ := guard_some hc
  have bounds := guard_some hb
  rw [← Array.all_toList, List.toList_toArray, List.all_eq_true] at bounds
  exact ⟨fits, paint, count, nums, fun s hs => of_decide_eq_true (bounds s hs), he.symm⟩

private def start (p : Page) : File.Builder :=
  (File.Builder.add {} .pageInfo p.number (File.pageInfoData p.info)).2

private theorem encodeWith_ok {body : Body}
    (h : encodeWith body L fmt p = some out) :
    pageFits L p = true ∧ canPaint p = true ∧
      ∃ b, body L p (pageRegion p) (sourceBitmap p) (start p) = some b ∧
        finishPage L fmt p b = some out := by
  simp only [encodeWith, bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, fits, _, paint, tail⟩ := h
  exact ⟨guard_some fits, guard_some paint, tail⟩

private theorem finish_generic (L : Limits) (fmt : Format) (p : Page) :
    finishPage L fmt p ⟨2, #[pageInfoSeg p, genericSeg p]⟩ =
      checkedBytes L fmt (genericSegs fmt p) := by
  cases fmt <;> cases hs : p.info.striped <;>
    simp only [finishPage, genericSegs, trailers, hs, Bool.false_eq_true, ↓reduceIte] <;> rfl

private theorem finish_symbols (L : Limits) (fmt : Format) (p : Page) :
    finishPage L fmt p ⟨3, #[pageInfoSeg p, dictionarySeg p, textSeg p]⟩ =
      checkedBytes L fmt (symbolSegs fmt p) := by
  cases fmt <;> cases hs : p.info.striped <;>
    simp only [finishPage, symbolSegs, trailers, hs, Bool.false_eq_true, ↓reduceIte] <;> rfl

/-- Recover all guards and the canonical generic segment list from encoder success. -/
theorem encodeGeneric_shape (h : encodeGeneric L fmt p = some out) :
    Encoded L fmt p (genericSegs fmt p) out := by
  obtain ⟨fits, paint, b, body, finish⟩ := encodeWith_ok (body := genericBody) h
  change some (⟨2, #[pageInfoSeg p, genericSeg p]⟩ : File.Builder) = some b at body
  cases body
  rw [finish_generic] at finish
  exact checkedBytes_ok fits paint finish

/-- Recover the exact symbol-page serialization and both sets of resource checks. -/
theorem encodeSymbols_shape (h : encodeSymbols L fmt p = some out) :
    Encoded L fmt p (symbolSegs fmt p) out ∧ SymbolGuards L p := by
  obtain ⟨fits, paint, b, body, finish⟩ := encodeWith_ok (body := symbolBody) h
  simp only [symbolBody, bind, Option.bind_eq_some_iff] at body
  obtain ⟨_, hg, _, hd, hb⟩ := body
  obtain ⟨perDict, total, instances, w, ht, retained, work⟩ := guard_some hg
  refine ⟨?_, ⟨perDict, total, instances, w, ht, retained, work, guard_some hd⟩⟩
  change some (⟨3, #[pageInfoSeg p, dictionarySeg p, textSeg p]⟩ : File.Builder) = some b at hb
  cases hb
  rw [finish_symbols] at finish
  exact checkedBytes_ok fits paint finish

end JBIG2.Encode.RoundTrip
