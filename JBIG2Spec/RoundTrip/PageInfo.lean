import JBIG2Spec.RoundTrip.Selection
import JBIG2Spec.RoundTrip.Page
import JBIG2Spec.RoundTrip.ReadSegment
import JBIG2Spec.Decode.Control

/-!
# Opening a reference-encoded page (Plan.md §§4 C12, 5.3, T.88 7.4.8–11 and 8.2)

The first segment opens one page at node index zero. A declared height charges the
complete packed raster immediately. An unknown height starts with an empty buffer.
Page information and all three trailer parsers receive exact segment slices.
-/

namespace JBIG2.Encode.RoundTrip

variable {L : Limits} {p : Page} {r : Reader}

/-- All fields of the page information fit their on-wire widths. -/
theorem pageInfo_wf (hp : pageFits L p = true) : PageInfo.WF p.info := by
  simp only [pageFits, decide_eq_true_eq] at hp
  obtain ⟨_, _, _, w, _, hw, _, hh, h, hx, hy, hs, _, _, hop, _⟩ := hp
  refine ⟨w.symm ▸ hw, ?_, hx, hy, hop, hs, ?_⟩
  · unfold unknownPageHeight at hh h
    omega
  · intro hu
    exact (h.resolve_left (fun e => (Nat.ne_of_lt hh) (e.symm.trans hu))).2

/-- For known height the header describes the actual raster, so the same
side and area guards apply. Unknown height requires only the width here. -/
theorem pageInfo_within (hp : pageFits L p = true) : PageInfo.WithinLimits L p.info := by
  simp only [pageFits, decide_eq_true_eq] at hp
  obtain ⟨_, _, _, w, _, _, _, _, h, _, _, _, _, _, _, hw, hh, area, _⟩ := hp
  unfold PageInfo.WithinLimits
  rw [w]
  refine ⟨hw, fun known => ?_⟩
  rw [h.resolve_right (fun a => known a.1)]
  exact ⟨hh, area⟩

/-- Parsing the 19-byte page information restores every field and consumes
the entire data part. -/
theorem pageInfo_rd (hp : pageFits L p = true) (hd : Rd r (File.pageInfoData p.info)) :
    ∃ next, parsePageInfo L r = .ok (p.info, next) ∧ Rd next [] :=
  Spec.SegmentRoundTrip.parsePageInfo_rd (pageInfo_wf hp) (pageInfo_within hp) hd

/-- The stripe terminator gives the last row of the actual raster. -/
theorem endOfStripe_rd (hp : pageFits L p = true)
    (hd : Rd r (File.endOfStripeData (p.bitmap.height - 1))) :
    ∃ next, parseEndOfStripe r = .ok (⟨p.bitmap.height - 1⟩, next) ∧ Rd next [] := by
  simp only [pageFits, decide_eq_true_eq] at hp
  obtain ⟨_, _, _, _, _, _, _, hh, _⟩ := hp
  unfold unknownPageHeight at hh
  exact Spec.SegmentRoundTrip.parseEndOfStripe_rd
    (e := ⟨p.bitmap.height - 1⟩) (by dsimp; omega) hd

/-- The sequential page terminator is an exact empty data slice. -/
theorem endOfPage_rd (hd : Rd r serialiseEndOfPage) :
    parseEndOfPage r = .ok ((), r) :=
  Spec.SegmentRoundTrip.parseEndOfPage_rd hd

/-- The sequential file terminator is an exact empty data slice. -/
theorem endOfFile_rd (hd : Rd r serialiseEndOfFile) :
    parseEndOfFile r = .ok ((), r) :=
  Spec.SegmentRoundTrip.parseEndOfFile_rd hd

/-- The page information segment emitted before either page body. -/
def pageInfoSeg (p : Page) : File.Seg :=
  { header := File.mkHeader 0 .pageInfo p.number [] false []
      (some (File.pageInfoData p.info).length)
    data := File.pageInfoData p.info }

/-- The first known-height allocation fits the decoded-byte limit. -/
theorem pageInfo_check (hp : pageFits L p = true) (known : p.info.height ≠ unknownPageHeight)
    (len off : Nat) :
    (L.forSegment len).check .decodedBytes (Control.packedBytes p.info.width p.info.height)
      .page off = .ok () := by
  simp only [pageFits, decide_eq_true_eq] at hp
  obtain ⟨_, _, _, w, _, _, _, _, h, _, _, _, _, _, _, _, _, _, bytes, _⟩ := hp
  rw [w, h.resolve_right (fun a => known a.1)]
  exact (Limits.check_ok_iff ..).mpr bytes

variable {inp : Input} {n : Node} {ps : Spec.PageState}

/-- Opening node zero in the initially empty control state, with the page
allocation supplied by the page-state round trip. -/
theorem pageInfo_step (d : Spec.Control.Payloads) (opt : DecodeOptions)
    (hp : pageFits L p = true) (hd : Describes inp n.seg (pageInfoSeg p))
    (ha : n.assoc = .page p.number)
    (hn : Spec.PageState.new (L.forSegment (File.pageInfoData p.info).length)
      p.info n.seg.dataStart = .ok ps) :
    Spec.Control.step d L opt inp {} 0 n =
      .ok (.cont (({} : Spec.Control.State).openNew p.number 0 ps)) := by
  obtain ⟨r, hr, hbytes⟩ := hd.dataReader
  have ht : n.type = .pageInfo := by rw [Node.type, hd.header]; rfl
  have hl : n.seg.dataLen = (File.pageInfoData p.info).length := hd.dataLen
  have hpage : Control.pageOf n = p.number := by rw [Control.pageOf, ha]
  obtain ⟨next, hparse, _⟩ := Spec.SegmentRoundTrip.parsePageInfo_rd
    (L := L.forSegment (File.pageInfoData p.info).length)
    (pageInfo_wf hp) (pageInfo_within hp) (rd_withStage hbytes .page)
  simp only [Spec.Control.step, hr, ht, hl, hparse, hpage, bind, Except.bind, pure, Except.pure]
  by_cases known : p.info.height ≠ unknownPageHeight
  · simp only [Nat.zero_add, pageInfo_check hp known, hn, ite_self]
  · simp only [known, ↓reduceIte, hn]

/-- The initial state charges the full packed raster for known height and
zero bytes for unknown height. Both fit the decoded-byte budget. -/
theorem pageInfo_budget (hp : pageFits L p = true)
    (hb : ps.bitmap.bytes = if p.info.height = unknownPageHeight then 0
      else Control.packedBytes p.bitmap.width p.bitmap.height) :
    let st := ({} : Spec.Control.State).openNew p.number 0 ps
    st.buffered = (if p.info.height = unknownPageHeight then 0
      else Control.packedBytes p.bitmap.width p.bitmap.height) ∧
    st.buffered ≤ L.maxDecodedBytes := by
  have bytes := (pageFits_bytes hp).1
  simp only [Spec.Control.State.openNew, Nat.zero_add, hb, true_and]
  split
  · exact Nat.zero_le _
  · exact bytes

/-- Strict decoding advances to the first body segment with the page open.
The page information has no referred segments to release. -/
theorem pageInfo_walk (d : Spec.Control.Payloads) (rest : List Node)
    (hp : pageFits L p = true) (hd : Describes inp n.seg (pageInfoSeg p))
    (ha : n.assoc = .page p.number) (href : n.refs = [])
    (hn : Spec.PageState.new (L.forSegment (File.pageInfoData p.info).length)
      p.info n.seg.dataStart = .ok ps) :
    Spec.Control.walk d L .strict inp (n :: rest) 0 {} =
      Spec.Control.walk d L .strict inp rest 1
        (({} : Spec.Control.State).openNew p.number 0 ps) := by
  refine walk_cont rest (pageInfo_step d .strict hp hd ha hn) ?_ ?_
  · rw [Spec.Control.releaseReferred, href]
    rfl
  · rw [initialPage_new_forSegment hp] at hn
    cases hn
    simp only [Spec.Control.State.openNew, Nat.zero_add]
    exact initialPage_retained _ hp

end JBIG2.Encode.RoundTrip
