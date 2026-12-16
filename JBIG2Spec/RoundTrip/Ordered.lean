import JBIG2.EmbeddedOrder
import JBIG2Spec.RoundTrip.Validation

/-!
# Logical order of reference encodings (Plan §§4 C12, 5.3, T.88 7.1, D.1, D.3)

Both writers number their segments consecutively from the page information
through any stripe and page trailers. Header correspondence transfers this
order to the parsed records, so the embedded ordering step leaves the exact
input of the validation proofs unchanged.
-/

namespace JBIG2.Encode.RoundTrip

variable {inp : Input} {ss : List Segment} {fmt : Format} {p : Page}

/-- The parsed segment numbers are exactly the writer's numbers in list order. -/
theorem DescribesAll.numbers {segs : List File.Seg} (h : DescribesAll inp ss segs) :
    ss.map (fun s => s.header.number) = segs.map (fun s => s.header.number) := by
  induction h with
  | nil => rfl
  | cons hd _ ih => simp only [List.map_cons, hd.header, ih]

/-- Increasing writer numbers give increasing parsed numbers. -/
theorem DescribesAll.increasing {segs : List File.Seg} (h : DescribesAll inp ss segs)
    (ordered : (segs.map (fun s => s.header.number)).Pairwise (· < ·)) :
    ss.Pairwise (fun a b => a.header.number < b.header.number) := by
  rw [← h.numbers] at ordered
  exact List.pairwise_map.mp ordered

/-- Page information, generic region and all applicable trailers are in strict order. -/
theorem generic_increasing (h : DescribesAll inp ss (genericSegs fmt p)) :
    ss.Pairwise (fun a b => a.header.number < b.header.number) := by
  apply h.increasing
  cases fmt <;> cases hs : p.info.striped <;>
    simp [genericSegs, trailers, endSegs, hs, pageInfoSeg, genericSeg, endOfStripeSeg,
      endOfPageSeg, endOfFileSeg, File.mkHeader]

/-- The symbol dictionary precedes its text region between page information and trailers. -/
theorem symbols_increasing (h : DescribesAll inp ss (symbolSegs fmt p)) :
    ss.Pairwise (fun a b => a.header.number < b.header.number) := by
  apply h.increasing
  cases fmt <;> cases hs : p.info.striped <;>
    simp [symbolSegs, trailers, endSegs, hs, pageInfoSeg, dictionarySeg, textSeg,
      endOfStripeSeg, endOfPageSeg, endOfFileSeg, File.mkHeader]

private theorem writer_orderEmbedded
    (h : ss.Pairwise (fun a b => a.header.number < b.header.number)) :
    ParsedFile.orderEmbedded ⟨writerHeader fmt, ss.toArray, 0, 0⟩ =
      ⟨writerHeader fmt, ss.toArray, 0, 0⟩ := by
  apply ParsedFile.orderEmbedded_of_increasing
  simpa using h

/-- Embedded normalization preserves the parsed file used by `generic_validate`. -/
theorem generic_orderEmbedded (h : DescribesAll inp ss (genericSegs fmt p)) :
    ParsedFile.orderEmbedded ⟨writerHeader fmt, ss.toArray, 0, 0⟩ =
      ⟨writerHeader fmt, ss.toArray, 0, 0⟩ :=
  writer_orderEmbedded (generic_increasing h)

/-- Embedded normalization preserves the parsed file used by `symbols_validate`. -/
theorem symbols_orderEmbedded (h : DescribesAll inp ss (symbolSegs fmt p)) :
    ParsedFile.orderEmbedded ⟨writerHeader fmt, ss.toArray, 0, 0⟩ =
      ⟨writerHeader fmt, ss.toArray, 0, 0⟩ :=
  writer_orderEmbedded (symbols_increasing h)

end JBIG2.Encode.RoundTrip
