import JBIG2Spec.RoundTrip.Start
import JBIG2Spec.RoundTrip.Trailer
import JBIG2Spec.RoundTrip.WalkGeneric
import JBIG2Spec.RoundTrip.WalkSymbols

/-!
# C12: reconstructing the page from validated writer nodes

Plan.md §§4–5, T.88 (08/2018) 7.1, clause 8 and Annex D.
The page information step opens one page. Both region bodies produce
the painted state required by the trailer proof. All local nodes belong
to this page, so selecting it in embedded decoding preserves the walk.
-/

namespace JBIG2.Encode.RoundTrip

open Control (pageOf)
open Spec.Control (payloads)

variable {L : Limits} {p : Page} {inp : Input} {ss : List Segment} {fmt : Format}
  {s : Structure}

private theorem prepend_page {n : Node} {ns : List Node} {k : Nat}
    (ha : n.assoc = .page k) (h : ∀ m ∈ ns, pageOf m = k ∨ pageOf m = 0) :
    ∀ m ∈ n :: ns, pageOf m = k ∨ pageOf m = 0 := by
  intro m hm
  rcases List.mem_cons.mp hm with rfl | ht
  · exact .inl (by rw [pageOf, ha])
  · exact h m ht

private theorem info_walk {info : Segment} (rest : List Node) (hp : pageFits L p = true)
    (hi : Describes inp info (pageInfoSeg p)) :
    Spec.Control.walk payloads L .strict inp (writerNode info :: rest) 0 {} =
      Spec.Control.walk payloads L .strict inp rest 1
        (({} : Spec.Control.State).openNew p.number 0
          (initialPage (L.forSegment (File.pageInfoData p.info).length) p)) := by
  exact pageInfo_walk payloads rest hp (n := writerNode info) hi (infoNode_fields hp hi).2
    (by rw [writerNode, hi.header]; rfl) (initialPage_new_forSegment hp _ _)

/-- A validated generic page decodes to the input raster and metadata in both
the strict file walk and the embedded walk selecting this page. -/
theorem generic_structure (hp : pageFits L p = true) (hc : canPaint p = true)
    (hd : DescribesAll inp ss (genericSegs fmt p)) (hn : s.nodes.toList = ss.map writerNode)
    (hpages : pageNumbers s = [p.number]) :
    Spec.decodeStructure L .strict inp s = .ok #[p.toSpec] ∧
    Spec.decodeStructure L { DecodeOptions.strict with pages := .only p.number } inp s =
      .ok #[p.toSpec] := by
  unfold genericSegs at hd
  obtain ⟨info, body, rfl, hi, hbody⟩ := hd.uncons
  obtain ⟨region, tail, rfl, hr, ht⟩ := hbody.uncons
  have ha : (writerNode region).assoc = .page p.number :=
    local_assoc (s := region) hp (by rw [hr.header]; rfl) (by rw [hr.header]; nofun)
  have hsel : ∀ m ∈ s.nodes.toList, pageOf m = p.number ∨ pageOf m = 0 := by
    rw [hn, List.map_cons, List.map_cons]
    exact prepend_page (infoNode_fields hp hi).2 (prepend_page ha (trailers_pages ht))
  rw [decodeStructure_only L inp hsel, and_self]
  obtain ⟨st, hw, ho, hb, hz, he, hret⟩ := generic_walk (tail.map writerNode) hp hc
    (n := writerNode region) hr ha (by rw [writerNode, hr.header]; rfl)
  unfold Spec.decodeStructure Spec.decodeStructureWith
  rw [hn, List.map_cons, List.map_cons, info_walk _ hp hi, hw, hpages]
  apply trailers_ordered hp ht ho hb hz he
  rw [hret, Nat.zero_add, hb]
  exact (pageFits_bytes hp).2

/-- The dictionary and text body has the same singleton result in both
walks, including the original page number, page information and fill pixel. -/
theorem symbols_structure (hp : pageFits L p = true) (hc : canPaint p = true)
    (g : SymbolGuards L p) (hd : DescribesAll inp ss (symbolSegs fmt p))
    (hn : s.nodes.toList = ss.map writerNode) (hpages : pageNumbers s = [p.number]) :
    Spec.decodeStructure L .strict inp s = .ok #[p.toSpec] ∧
    Spec.decodeStructure L { DecodeOptions.strict with pages := .only p.number } inp s =
      .ok #[p.toSpec] := by
  unfold symbolSegs at hd
  obtain ⟨info, body, rfl, hi, hbody⟩ := hd.uncons
  obtain ⟨dict, rest, rfl, hdic, hrest⟩ := hbody.uncons
  obtain ⟨txt, tail, rfl, htxt, ht⟩ := hrest.uncons
  have ha : (writerNode dict).assoc = .page p.number :=
    local_assoc (s := dict) hp (by rw [hdic.header]; rfl) (by rw [hdic.header]; nofun)
  have hta : (writerNode txt).assoc = .page p.number :=
    local_assoc (s := txt) hp (by rw [htxt.header]; rfl) (by rw [htxt.header]; nofun)
  have hsel : ∀ m ∈ s.nodes.toList, pageOf m = p.number ∨ pageOf m = 0 := by
    rw [hn, List.map_cons, List.map_cons, List.map_cons]
    exact prepend_page (infoNode_fields hp hi).2
      (prepend_page ha (prepend_page hta (trailers_pages ht)))
  rw [decodeStructure_only L inp hsel, and_self]
  obtain ⟨st, hw, ho, hb, hz, he, hret⟩ := symbols_walk (tail.map writerNode) hp hc g
    (n := writerNode dict) (t := writerNode txt) hdic ha (by rw [writerNode, hdic.header]; rfl)
    htxt hta (by rw [writerNode, htxt.header]; rfl)
  unfold Spec.decodeStructure Spec.decodeStructureWith
  rw [hn, List.map_cons, List.map_cons, List.map_cons, info_walk _ hp hi, hw, hpages]
  apply trailers_ordered hp ht ho hb hz he
  rw [hret, Nat.zero_add, hb]
  exact (pageFits_bytes hp).2

end JBIG2.Encode.RoundTrip
