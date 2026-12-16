import JBIG2Spec.RoundTrip.Reference

/-!
# Validation of one reference page (Plan §§4 C12, 5.3, T.88 7.2–3 and Annex D)

The two bodies use the same final checks. Only a sequential stream supplies
a file header and explicit end markers. In either format the validated graph
has the writer's nodes in order and exactly the original page number.
-/

namespace JBIG2.Encode.RoundTrip

/-- The header returned by the corresponding parser on a reference encoding. -/
def writerHeader : Format → Option JBIG2.FileHeader
  | .sequential => some ⟨.sequential, false, some 1, false⟩
  | .embedded => none

variable {L : Limits} {fmt : Format} {inp : Input} {ss : List Segment} {p : Page}

private theorem validate_loop {opt : Options} {info : Segment} {tail : List Segment}
    {result : { a : Array Node // Valid a }} {fin : Aux}
    (assoc : (writerNode info).assoc = .page p.number)
    (run : loop L opt (fmt == .sequential) (info :: tail) #[] {} valid_empty = .ok (result, fin))
    (order : result.val.toList = (info :: tail).map writerNode)
    (pages : fin.pages = #[0])
    (ended : fmt = .sequential → checkEnded result.val fin.ended fin.pages.toList = .ok ()) :
    ∃ s, validate L ⟨writerHeader fmt, (info :: tail).toArray, 0, 0⟩ opt = .ok s ∧
      s.nodes.toList = (info :: tail).map writerNode ∧ pageNumbers s = [p.number] := by
  obtain ⟨nodes, hv⟩ := result
  change nodes.toList = _ at order
  refine ⟨⟨writerHeader fmt, nodes, #[0], hv⟩, validate_ok_iff.mpr ?_, order, ?_⟩
  · have org : (writerHeader fmt).isSome = (fmt == .sequential) := by cases fmt <;> rfl
    simp only [validateV, org, run]
    cases fmt with
    | embedded => rw [pages]; rfl
    | sequential =>
      have he : checkEnded nodes fin.ended fin.pages.toList = .ok () := ended rfl
      rw [he, pages]
      rfl
  · have first : nodes[0]? = some (writerNode info) := by
      rw [← Array.getElem?_toList, order]
      rfl
    simp [pageNumbers, first, Control.pageOf, assoc]

/-- Validate the generic page under either organization. Its only page index
points to the initial page information, including for unknown-height pages. -/
theorem generic_validate (opt : Options) (hp : pageFits L p = true)
    (hd : DescribesAll inp ss (genericSegs fmt p)) :
    ∃ s, validate L ⟨writerHeader fmt, ss.toArray, 0, 0⟩ opt = .ok s ∧
      s.nodes.toList = ss.map writerNode ∧ pageNumbers s = [p.number] := by
  unfold genericSegs at hd
  obtain ⟨info, body, rfl, hi, hb⟩ := hd.uncons
  obtain ⟨region, tail, rfl, hr, ht⟩ := hb.uncons
  obtain ⟨valid, start⟩ := loop_generic_start opt (fmt == .sequential) hp hi hr tail
  obtain ⟨result, fin, finish, order, pages, ended⟩ :=
    loop_trailers opt hp ht (generic_trailerPrefix hp hi region) valid
  exact validate_loop (infoNode_fields hp hi).2 (start.trans finish)
    (by simpa using order) pages ended

/-- Validate the dictionary and text page under either organization. Node
indices agree with segment numbers, including the text reference to index 1. -/
theorem symbols_validate (opt : Options) (hp : pageFits L p = true)
    (hd : DescribesAll inp ss (symbolSegs fmt p)) :
    ∃ s, validate L ⟨writerHeader fmt, ss.toArray, 0, 0⟩ opt = .ok s ∧
      s.nodes.toList = ss.map writerNode ∧ pageNumbers s = [p.number] := by
  unfold symbolSegs at hd
  obtain ⟨info, body, rfl, hi, hb⟩ := hd.uncons
  obtain ⟨dict, rest, rfl, hdic, hr⟩ := hb.uncons
  obtain ⟨text, tail, rfl, htext, ht⟩ := hr.uncons
  obtain ⟨valid, start⟩ := loop_symbols_start opt (fmt == .sequential) hp hi hdic htext tail
  obtain ⟨result, fin, finish, order, pages, ended⟩ :=
    loop_trailers opt hp ht (symbols_trailerPrefix hp hi dict text) valid
  exact validate_loop (infoNode_fields hp hi).2 (start.trans finish)
    (by simpa using order) pages ended

end JBIG2.Encode.RoundTrip
