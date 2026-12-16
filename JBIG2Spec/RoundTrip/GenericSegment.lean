import JBIG2Spec.RoundTrip.Paint
import JBIG2Spec.Decode.Regions
import JBIG2Spec.GenericRoundTrip
import JBIG2Spec.RoundTrip.Payload
import JBIG2Spec.SegmentDataRoundTrip

/-!
# Generic page segment round trip (Plan.md §§4 C12, 5.3, T.88 6.2 and 7.4.6)

The encoder emits a known-length arithmetic region with the actual page dimensions,
even when page information specifies an unknown height. Read its header and apply C6
to the remaining bytes. Segment dispatch changes only the work limit, so the size
checks are exactly those already required by the page guard.
-/

namespace JBIG2.Encode.RoundTrip

/-- The encoder's full-page region has representable dimensions and origin. -/
theorem genericHeader_wf {L : Limits} {p : Page} (hp : pageFits L p = true) :
    GenericRegionHeaderWF (genericHeader (pageRegion p)) := by
  simp only [pageFits, decide_eq_true_eq] at hp
  obtain ⟨_, _, _, _, _, w, _, h, _⟩ := hp
  refine ⟨⟨w, ?_, Nat.zero_lt_succ _, Nat.zero_lt_succ _⟩, ?_, ⟨rfl, ?_⟩⟩
  · change p.bitmap.height < 4294967296
    unfold unknownPageHeight at h
    omega
  · change GenericFlags.WF ⟨false, 3, false, false⟩
    unfold GenericFlags.WF
    decide
  · change ∀ a ∈ [⟨2, -1⟩], ATPixel.WF a
    simp [ATPixel.WF]

/-- Template 3 with the nominal AT and no skip bitmap recovers the source by C6. -/
theorem genericCoded_roundTrip (p : Page) :
    let hd := genericHeader (pageRegion p)
    Spec.Generic.decodeFresh (File.genericParams hd) (File.genericCoded hd (sourceBitmap p)) =
      some (sourceBitmap p) :=
  Spec.GenericRoundTrip.c6_generic_roundTrip
    (p := File.genericParams (genericHeader (pageRegion p))) rfl
    (sourceBitmap_wf p) rfl rfl (Spec.GenericRoundTrip.skipZero_none rfl _)

/-- Parse the complete data emitted by `genericBody` and decode through the
specification segment procedure with the segment-specific work budget. -/
theorem generic_segment {L : Limits} {p : Page} {r : Reader}
    (hp : pageFits L p = true)
    (hd : Rd r (File.genericData (genericHeader (pageRegion p)) (sourceBitmap p))) :
    let data := File.genericData (genericHeader (pageRegion p)) (sourceBitmap p)
    Spec.decodeGenericSegment (L.forSegment data.length) r false =
      .ok (pageRegion p, sourceBitmap p) := by
  let hdr := genericHeader (pageRegion p)
  let limits := L.forSegment (File.genericData hdr (sourceBitmap p)).length
  obtain ⟨next, hparse, hnext⟩ := Spec.SegmentDataRoundTrip.rd_genericRegionHeader
    (l := File.genericCoded hdr (sourceBitmap p)) (genericHeader_wf hp) hd
  have hsize : checkBitmapSize limits hdr.region.width hdr.region.height .generic next.pos =
      .ok () := by
    simp only [pageFits, decide_eq_true_eq] at hp
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, w, h, area, _⟩ := hp
    exact (checkBitmapSize_ok_iff ..).mpr ⟨w, h, area⟩
  have hm : hdr.flags.mmr = false := rfl
  have hmq : Spec.decodeGenericMQ limits hdr next = .ok (sourceBitmap p) := by
    unfold Spec.decodeGenericMQ
    simp only [hm, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hsize, segment_of_rd hnext]
    have hs := genericCoded_roundTrip p
    unfold File.genericParams at hs
    rw [hs]
    rfl
  change Spec.decodeGenericSegment limits r false = _
  unfold Spec.decodeGenericSegment
  change parseGenericRegionHeader r = .ok (hdr, next) at hparse
  simp only [hparse, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure,
    GenericFlags.checkMMR, hm, Bool.false_and, hmq]
  rfl

/-- The production decoder returns the same region and a packed copy of the
source bitmap. The declaration uses the exact data length charged at dispatch. -/
theorem generic_source {L : Limits} {p : Page} {r : Reader}
    (hp : pageFits L p = true)
    (hd : Rd r (File.genericData (genericHeader (pageRegion p)) (sourceBitmap p))) :
    let data := File.genericData (genericHeader (pageRegion p)) (sourceBitmap p)
    let limits := L.forSegment data.length
    ∃ b, decodeGenericSegment limits r false = .ok (pageRegion p, b) ∧
      b.toSpec = sourceBitmap p ∧
      Spec.decodeGenericSegment limits r false = .ok (pageRegion p, sourceBitmap p) := by
  let limits := L.forSegment
    (File.genericData (genericHeader (pageRegion p)) (sourceBitmap p)).length
  have hs := generic_segment hp hd
  have he := (Spec.decodeGenericSegment_eq limits r false).trans hs
  dsimp only
  cases h : decodeGenericSegment limits r false with
  | error => rw [h] at he; cases he
  | ok v =>
    obtain ⟨ri, b⟩ := v
    rw [h] at he
    simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, hb⟩ := he
    exact ⟨b, rfl, hb, hs⟩

end JBIG2.Encode.RoundTrip
