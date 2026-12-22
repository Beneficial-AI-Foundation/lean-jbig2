import JBIG2Spec.Decode
import JBIG2Spec.RoundTrip.Emission
import JBIG2Spec.RoundTrip.Selection
import JBIG2Spec.RoundTrip.Shape
import JBIG2Spec.RoundTrip.Step

/-!
# C12: walking the page trailers

Plan.md §§4–5, T.88 (08/2018) 7.4.9–11, 8.2 and Annex D.
Both reference bodies leave one painted page. A striped page receives its
last row before emission. The file path emits at end of page, then stops at
end of file. The embedded path emits at end of input.
-/

namespace JBIG2.Encode.RoundTrip

open Spec.Control (State payloads walk emitAll)
open Control (pageOf packedBytes)

variable {L : Limits} {p : Page} {inp : Input} {s : Segment} {ss : List Segment}
  {fmt : Format} {n : Nat} {st : State}

private theorem pageOf_local {seg : File.Seg} (h : Describes inp s seg)
    (ht : (seg.header.type == .endOfFile) = false) :
    pageOf (writerNode s) = seg.header.page := by
  simp only [pageOf, writerNode, h.header, resolveAssoc, ht, Bool.false_or]
  by_cases hx : seg.header.page = 0 <;> simp [hx]

private theorem endSegs_pages (hd : DescribesAll inp ss (endSegs fmt p n)) :
    ∀ t ∈ ss.map writerNode, pageOf t = p.number ∨ pageOf t = 0 := by
  cases fmt with
  | embedded => simp [DescribesAll.eq_nil hd]
  | sequential =>
    obtain ⟨e, tail, rfl, he, rest⟩ := DescribesAll.uncons hd
    obtain ⟨f, last, rfl, hf, empty⟩ := DescribesAll.uncons rest
    rw [empty.eq_nil]
    have hep : pageOf (writerNode e) = p.number := pageOf_local he rfl
    have hfp : pageOf (writerNode f) = 0 := by
      unfold pageOf writerNode
      rw [hf.header]
      rfl
    simp [hep, hfp]

/-- Every trailer is associated with the sole page or is the global end of
file, so all trailer nodes pass the embedded page-selection test. -/
theorem trailers_pages (hd : DescribesAll inp ss (trailers fmt p n)) :
    ∀ t ∈ ss.map writerNode, pageOf t = p.number ∨ pageOf t = 0 := by
  unfold trailers at hd
  split at hd
  · obtain ⟨s, tail, rfl, hs, rest⟩ := hd.uncons
    have he : pageOf (writerNode s) = p.number := pageOf_local hs rfl
    intro t ht
    rcases List.mem_cons.mp (show t ∈ writerNode s :: tail.map writerNode from ht) with rfl | hm
    · exact .inl he
    · exact endSegs_pages rest t hm
  · exact endSegs_pages hd

private theorem eof_walk (hd : Describes inp s (endOfFileSeg n)) (L : Limits)
    (st : State) (i : Nat) :
    walk payloads L .strict inp [writerNode s] i st = .ok st := by
  obtain ⟨r, hr, hd'⟩ := hd.dataReader
  have ht : (writerNode s).type = .endOfFile := by
    rw [Node.type, writerNode, hd.header]
    rfl
  have hread := endOfFile_rd hd'
  simp only [walk, Spec.Control.step, show (writerNode s).seg = s from rfl, ht, hr,
    hread, bind, Except.bind, pure, Except.pure]
  rfl

private theorem endPage_nonincreasing {next : State} {P : Limits} {off : Nat}
    (ho : st.opened.toList = [(p.number, ⟨p.number, 0, finalPage P p⟩)])
    (done : Spec.Control.endPage L st p.number off = .ok next) :
    next.retained + next.buffered ≤ st.retained + st.buffered := by
  simp only [Spec.Control.endPage, State.close, get_singleton ho, Option.map_some,
    Spec.Control.emitPage, bind, Except.bind, pure, Except.pure] at done
  split at done
  · contradiction
  · split at done
    · contradiction
    · cases done
      exact Nat.add_le_add (Nat.sub_le ..) (Nat.sub_le ..)

private theorem eop_walk {next : State} {P : Limits}
    (hd : Describes inp s (endOfPageSeg p n))
    (ho : st.opened.toList = [(p.number, ⟨p.number, 0, finalPage P p⟩)])
    (he : Spec.Control.endPage (L.forSegment 0) st p.number s.dataStart = .ok next)
    (bound : st.retained + st.buffered ≤ L.maxRetainedBytes) (rest : List Node) :
    walk payloads L .strict inp (writerNode s :: rest) n st =
      walk payloads L .strict inp rest (n + 1) next := by
  obtain ⟨r, hr, hd'⟩ := hd.dataReader
  have ht : (writerNode s).type = .endOfPage := by
    rw [Node.type, writerNode, hd.header]
    rfl
  have hlen : s.dataLen = 0 := hd.dataLen
  have hpg : pageOf (writerNode s) = p.number := pageOf_local hd rfl
  have href : (writerNode s).refs = [] := by rw [writerNode, hd.header]; rfl
  have hread := endOfPage_rd (rd_withStage hd' .page)
  have hop : Spec.Control.openPage st (writerNode s) = .ok (finalPage P p) := by
    rw [Spec.Control.openPage, hpg, page_singleton ho]
  refine walk_cont (next := next) rest ?_ ?_ (Nat.le_trans (endPage_nonincreasing ho he) bound)
  · simp only [Spec.Control.step, show (writerNode s).seg = s from rfl, ht, hlen, hr,
      hop, hpg, hread, he, bind, Except.bind, pure, Except.pure]
  · rw [Spec.Control.releaseReferred, href]
    rfl

private theorem endSegs_walk {P : Limits} (hp : pageFits L p = true)
    (hd : DescribesAll inp ss (endSegs fmt p n))
    (ho : st.opened.toList = [(p.number, ⟨p.number, 0, finalPage P p⟩)])
    (hz : st.decoded = 0) (he : st.pages = #[])
    (bound : st.retained + st.buffered ≤ L.maxRetainedBytes) :
    ∃ next out, walk payloads L .strict inp (ss.map writerNode) n st = .ok next ∧
      emitAll L next 0 = .ok out ∧ out.pages = #[p.toSpec] := by
  cases fmt with
  | embedded =>
    rw [DescribesAll.eq_nil hd]
    exact ⟨st, emitted st p, rfl, emitAll_final hp ho he hz 0, emitted_pages st p⟩
  | sequential =>
    obtain ⟨e, tail, rfl, hend, rest⟩ := DescribesAll.uncons hd
    obtain ⟨f, last, rfl, hf, empty⟩ := rest.uncons
    obtain ⟨next, hnext, hn, hpages, _, _⟩ := endPage_final hp ho he hz e.dataStart
    refine ⟨next, _, ?_, emitAll_empty L 0 hn, hpages⟩
    rw [empty.eq_nil, List.map_cons, eop_walk hend ho hnext bound]
    exact eof_walk hf L next _

private theorem stripe_walk {P : Limits} (hp : pageFits L p = true) (hP : pageFits P p = true)
    (hs : p.info.striped = true) (hd : Describes inp s (endOfStripeSeg p n))
    (ho : st.opened.toList = [(p.number, ⟨p.number, 0, paintedPage P p⟩)])
    (hb : st.buffered = packedBytes p.bitmap.width p.bitmap.height)
    (hz : st.decoded = 0) (he : st.pages = #[])
    (bound : st.retained + st.buffered ≤ L.maxRetainedBytes) (rest : List Node) :
    ∃ next : State,
      walk payloads L .strict inp (writerNode s :: rest) n st =
        walk payloads L .strict inp rest (n + 1) next ∧
      next.opened.toList = [(p.number, ⟨p.number, 0, finalPage P p⟩)] ∧
      next.decoded = 0 ∧ next.pages = #[] ∧
      next.retained + next.buffered ≤ L.maxRetainedBytes := by
  obtain ⟨r, hr, hd'⟩ := hd.dataReader
  obtain ⟨r', hread, _⟩ := endOfStripe_rd hp (rd_withStage hd' .page)
  have ht : (writerNode s).type = .endOfStripe := by
    rw [Node.type, writerNode, hd.header]
    rfl
  have hpg : pageOf (writerNode s) = p.number := pageOf_local hd rfl
  have href : (writerNode s).refs = [] := by rw [writerNode, hd.header]; rfl
  have hop : Spec.Control.openPage st (writerNode s) = .ok (paintedPage P p) := by
    rw [Spec.Control.openPage, hpg, page_singleton ho]
  let next := st.setPage p.number (finalPage P p)
  have hn : next.decoded = 0 ∧ next.pages = #[] ∧
      next.buffered = packedBytes p.bitmap.width p.bitmap.height := by
    unfold next
    rw [State.setPage, get_singleton ho]
    simp only [hz, he, hb, paintedPage_bytes, Nat.sub_self, Nat.zero_add]
    exact ⟨trivial, trivial, rfl⟩
  have hu : Spec.Control.updatePage (L.forSegment s.dataLen) st (writerNode s)
      (finalPage P p) s.dataStart = .ok next := by
    have hc : (L.forSegment s.dataLen).check .decodedBytes (next.decoded + next.buffered)
        .page s.dataStart = .ok () := by
      rw [hn.1, hn.2.2, Nat.zero_add]
      have hbytes := (pageFits_bytes hp).1
      exact (Limits.check_ok_iff ..).mpr hbytes
    rw [Spec.Control.updatePage, hpg]
    unfold next at hc
    simp only [hc, bind, Except.bind]
    rfl
  have live : next.retained + next.buffered ≤ L.maxRetainedBytes := by
    have same : next.retained = st.retained := by
      unfold next
      rw [State.setPage, get_singleton ho]
    rw [same, hn.2.2, ← hb]
    exact bound
  refine ⟨next, walk_cont (next := next) rest ?_ ?_ live, setPage_singleton ho _,
    hn.1, hn.2.1, live⟩
  · simp only [Spec.Control.step, show (writerNode s).seg = s from rfl, ht, hr, hop,
      hread, paintedPage_endOfStripe hP hs, hu, bind, Except.bind, pure, Except.pure]
  · rw [Spec.Control.releaseReferred, href]
    rfl

/-- Starting with either body's painted state, the stripe and terminal nodes
followed by implicit emission produce exactly the reference page. -/
theorem trailers_walk (hp : pageFits L p = true) (hd : DescribesAll inp ss (trailers fmt p n))
    (ho : st.opened.toList = [(p.number, ⟨p.number, 0,
      paintedPage (L.forSegment (File.pageInfoData p.info).length) p⟩)])
    (hb : st.buffered = packedBytes p.bitmap.width p.bitmap.height)
    (hz : st.decoded = 0) (he : st.pages = #[])
    (bound : st.retained + st.buffered ≤ L.maxRetainedBytes) :
    ∃ next out, walk payloads L .strict inp (ss.map writerNode) n st = .ok next ∧
      emitAll L next 0 = .ok out ∧ out.pages = #[p.toSpec] := by
  unfold trailers at hd
  split at hd
  · rename_i hs
    obtain ⟨s, tail, rfl, hstripe, rest⟩ := hd.uncons
    obtain ⟨next, hw, hopened, hzero, hempty, live⟩ :=
      stripe_walk hp (pageFits_forSegment hp _) hs hstripe ho hb hz he bound (tail.map writerNode)
    rw [List.map_cons, hw]
    exact endSegs_walk hp rest hopened hzero hempty live
  · rename_i hs
    rw [paintedPage_unstriped _ (Bool.eq_false_iff.mpr hs)] at ho
    exact endSegs_walk hp hd ho hz he bound

/-- The final two operations of the structure decoder preserve this singleton
when the validated page-information order lists the encoded page. -/
theorem trailers_ordered (hp : pageFits L p = true) (hd : DescribesAll inp ss (trailers fmt p n))
    (ho : st.opened.toList = [(p.number, ⟨p.number, 0,
      paintedPage (L.forSegment (File.pageInfoData p.info).length) p⟩)])
    (hb : st.buffered = packedBytes p.bitmap.width p.bitmap.height)
    (hz : st.decoded = 0) (he : st.pages = #[])
    (bound : st.retained + st.buffered ≤ L.maxRetainedBytes) :
    (do
      let next ← walk payloads L .strict inp (ss.map writerNode) n st
      let out ← emitAll L next 0
      pure (Spec.orderPages [p.number] out.pages)) = .ok #[p.toSpec] := by
  obtain ⟨next, out, hw, hem, hpages⟩ := trailers_walk hp hd ho hb hz he bound
  simp only [hw, hem, hpages, bind, Except.bind, pure, Except.pure]
  exact congrArg Except.ok (orderPages_singleton p.toSpec)

end JBIG2.Encode.RoundTrip
