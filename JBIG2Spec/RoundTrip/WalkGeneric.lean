import JBIG2Spec.RoundTrip.Selection
import JBIG2Spec.Decode
import JBIG2Spec.RoundTrip.Shape
import JBIG2Spec.RoundTrip.Emission
import JBIG2Spec.RoundTrip.GenericSegment

/-!
# C12: walking the generic page body

Plan.md §§4–5, T.88 (08/2018) 7.1, 7.4.6 and 8.2. The generic segment
uses its own work budget. The page retains the limits of its information
segment, including when its initially empty buffer grows to the full raster.
No pages have been emitted at the end of the body.
-/

namespace JBIG2.Encode.RoundTrip

open Spec.Control (State walk payloads)

variable {L : Limits} {p : Page} {inp : Input} {n : Node}

private theorem generic_update (hp : pageFits L p = true) (ha : n.assoc = .page p.number)
    (pageLimits : Limits) :
    let st := ({} : State).openNew p.number 0 (initialPage pageLimits p)
    let next := st.setPage p.number (paintedPage pageLimits p)
    Spec.Control.updatePage (L.forSegment n.seg.dataLen) st n (paintedPage pageLimits p)
        n.seg.dataStart = .ok next ∧
      next.buffered = Control.packedBytes p.bitmap.width p.bitmap.height ∧
      next.decoded = 0 ∧ next.pages = #[] := by
  intro st next
  have ho := openNew_singleton p.number 0 (initialPage pageLimits p)
  have hpage : Control.pageOf n = p.number := by rw [Control.pageOf, ha]
  have hstate : next.buffered = Control.packedBytes p.bitmap.width p.bitmap.height ∧
      next.decoded = 0 ∧ next.pages = #[] := by
    unfold next st
    rw [State.setPage, get_singleton ho]
    simp only [State.openNew, Nat.zero_add, Nat.sub_self, paintedPage_bytes, and_self]
  refine ⟨?_, hstate⟩
  rw [Spec.Control.updatePage, hpage]
  have hc : (L.forSegment n.seg.dataLen).check .decodedBytes
      (next.decoded + next.buffered) .page n.seg.dataStart = .ok () := by
    rw [hstate.1, hstate.2.1, Nat.zero_add]
    have hb := (pageFits_bytes hp).1
    exact (Limits.check_ok_iff ..).mpr hb
  change (do
    (L.forSegment n.seg.dataLen).check .decodedBytes
      (next.decoded + next.buffered) .page n.seg.dataStart
    pure next) = .ok next
  rw [hc]
  rfl

/-- The known-length immediate generic segment parses, paints the sole page
and charges its final packed size. The information index remains zero. -/
theorem generic_step (hp : pageFits L p = true) (hc : canPaint p = true)
    (hd : Describes inp n.seg (genericSeg p)) (ha : n.assoc = .page p.number) :
    let limits := L.forSegment (File.pageInfoData p.info).length
    let st := ({} : State).openNew p.number 0 (initialPage limits p)
    let next := st.setPage p.number (paintedPage limits p)
    Spec.Control.step payloads L .strict inp st 1 n = .ok (.cont next) ∧
      next.opened.toList = [(p.number, ⟨p.number, 0, paintedPage limits p⟩)] ∧
      next.buffered = Control.packedBytes p.bitmap.width p.bitmap.height ∧
      next.decoded = 0 ∧ next.pages = #[] := by
  intro limits st next
  obtain ⟨r, hr, hbytes⟩ := hd.dataReader
  have ht : n.type = .immediateLosslessGeneric := by rw [Node.type, hd.header]; rfl
  have hl : n.seg.header.dataLength.isNone = false := by rw [hd.header]; rfl
  have hpage : Control.pageOf n = p.number := by rw [Control.pageOf, ha]
  have ho := openNew_singleton p.number 0 (initialPage limits p)
  have hopen : Spec.Control.openPage st n = .ok (initialPage limits p) := by
    rw [Spec.Control.openPage, hpage, page_singleton ho]
  have hreg : Spec.decodeGenericSegment (L.forSegment n.seg.dataLen) r false =
      .ok (pageRegion p, sourceBitmap p) := by
    rw [hd.dataLen]
    exact generic_segment hp hbytes
  obtain ⟨hu, hb⟩ := generic_update hp ha limits
  refine ⟨?_, setPage_singleton ho _, hb⟩
  have hpaint := initialPage_placeRegion (L := limits) (pageFits_forSegment hp _)
    hc n.seg.dataStart DecodeOptions.strict.lenientOp
  change Spec.Control.updatePage (L.forSegment n.seg.dataLen) st n (paintedPage limits p)
    n.seg.dataStart = .ok next at hu
  simp only [Spec.Control.step, hr, ht, hopen, hl, hreg, bind, Except.bind, hpaint, hu]
  rfl

/-- The strict walk consumes the generic body at index one and continues at
index two with the fully painted page, for any remaining trailer nodes. -/
theorem generic_walk (rest : List Node) (hp : pageFits L p = true) (hc : canPaint p = true)
    (hd : Describes inp n.seg (genericSeg p)) (ha : n.assoc = .page p.number)
    (href : n.refs = []) :
    let limits := L.forSegment (File.pageInfoData p.info).length
    ∃ st : State, walk payloads L .strict inp (n :: rest) 1
        (({} : State).openNew p.number 0 (initialPage limits p)) =
        walk payloads L .strict inp rest 2 st ∧
      st.opened.toList = [(p.number, ⟨p.number, 0, paintedPage limits p⟩)] ∧
      st.buffered = Control.packedBytes p.bitmap.width p.bitmap.height ∧
      st.decoded = 0 ∧ st.pages = #[] ∧ st.retained = 0 := by
  intro limits
  obtain ⟨he, ho, hb, hz, hempty⟩ := generic_step hp hc hd ha
  let st := (({} : State).openNew p.number 0 (initialPage limits p)).setPage
    p.number (paintedPage limits p)
  have hr : st.retained = 0 := by
    unfold st
    rw [State.setPage, get_singleton (openNew_singleton p.number 0 (initialPage limits p))]
    rfl
  refine ⟨st, walk_cont rest he ?_ ?_, ho, hb, hz, hempty, hr⟩
  · rw [Spec.Control.releaseReferred, href]
    rfl
  · rw [hr, Nat.zero_add, hb]
    exact (pageFits_bytes hp).2

end JBIG2.Encode.RoundTrip
