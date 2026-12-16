import JBIG2.File

/-!
# Embedded segment order (Plan.md §§3, 5.2, T.88 7.1 and D.3)

An embedding can store the segments in any order. For graph validation,
retention and page composition, precedence is by segment number across
both input buffers. Move whole segment descriptors, keeping each source
and both byte offsets. Equal numbers remain in encounter order so that
validation can diagnose duplicates. Standalone files keep their physical
order for the increasing-number check required by D.1 and D.2.
-/

namespace JBIG2
namespace EmbeddedOrder

private def before (a b : Segment) : Bool :=
  decide (a.header.number ≤ b.header.number)

private theorem trans (a b c : Segment) :
    before a b → before b c → before a c := by
  simp only [before, decide_eq_true_eq]
  exact Nat.le_trans

private theorem total (a b : Segment) : before a b || before b a := by
  simp only [Bool.or_eq_true, before, decide_eq_true_eq]
  exact Nat.le_total _ _

/-- Stable merge sort on segment numbers, using O(n log n) comparisons. -/
def sort (ss : List Segment) : List Segment := ss.mergeSort before

/-- Nondecreasing logical order, allowing ties until duplicate checking. -/
def Ordered (ss : List Segment) : Prop :=
  ss.Pairwise fun a b => a.header.number ≤ b.header.number

/-- Sorting puts all lower segment numbers before higher ones. -/
theorem sort_ordered (ss : List Segment) : Ordered (sort ss) :=
  (List.pairwise_mergeSort trans total ss).imp fun h => of_decide_eq_true h

/-- Sorting preserves every complete segment descriptor and its multiplicity. -/
theorem sort_perm (ss : List Segment) : (sort ss).Perm ss :=
  List.mergeSort_perm ss before

/-- Every ordered subsequence survives, including any run of equal numbers. -/
theorem sort_stable {xs ss : List Segment} (h : Ordered xs) (sub : xs.Sublist ss) :
    xs.Sublist (sort ss) :=
  List.sublist_mergeSort trans total (h.imp fun h => decide_eq_true h) sub

/-- Input already in logical order is unchanged, even with ties. -/
theorem sort_eq_self {ss : List Segment} (h : Ordered ss) : sort ss = ss :=
  List.mergeSort_of_pairwise (h.imp fun h => decide_eq_true h)

end EmbeddedOrder

namespace ParsedFile

/-- Order the combined embedded segment array, preserving the parser's metadata.
A file header identifies a standalone file, which passes through unchanged. -/
def orderEmbedded (pf : ParsedFile) : ParsedFile :=
  match pf.header with
  | none => { pf with segments := (EmbeddedOrder.sort pf.segments.toList).toArray }
  | some _ => pf

/-- Embedded segments are in logical order after normalization. -/
theorem orderEmbedded_ordered {pf : ParsedFile} (h : pf.header = none) :
    EmbeddedOrder.Ordered pf.orderEmbedded.segments.toList := by
  simpa [orderEmbedded, h] using EmbeddedOrder.sort_ordered pf.segments.toList

/-- All original segment descriptors, including source and byte ranges, are preserved. -/
theorem orderEmbedded_perm (pf : ParsedFile) :
    pf.orderEmbedded.segments.toList.Perm pf.segments.toList := by
  unfold orderEmbedded
  split
  · simpa using EmbeddedOrder.sort_perm pf.segments.toList
  · exact List.Perm.refl _

/-- Ordered segment arrays are unchanged by normalization. -/
theorem orderEmbedded_eq_self {pf : ParsedFile} (h : EmbeddedOrder.Ordered pf.segments.toList) :
    pf.orderEmbedded = pf := by
  unfold orderEmbedded
  split
  · simp [EmbeddedOrder.sort_eq_self h]
  · rfl

/-- The encoder's strictly increasing numbers suffice for normalization to be the identity. -/
theorem orderEmbedded_of_increasing {pf : ParsedFile}
    (h : pf.segments.toList.Pairwise fun a b => a.header.number < b.header.number) :
    pf.orderEmbedded = pf :=
  orderEmbedded_eq_self (h.imp fun h => Nat.le_of_lt h)

/-- The segment bounds established by the embedded parser survive reordering. -/
theorem orderEmbedded_spec {L : Limits} {inp : Input} {pf : ParsedFile}
    (h : parseEmbedded L inp = .ok pf) :
    (∀ s ∈ pf.orderEmbedded.segments, s.Fits inp) ∧
      pf.orderEmbedded.segments.size ≤ L.maxSegments := by
  obtain ⟨fits, size⟩ := parseEmbedded_spec h
  have perm := orderEmbedded_perm pf
  constructor
  · intro s hs
    apply fits
    simpa using perm.mem_iff.mp (by simpa using hs : s ∈ pf.orderEmbedded.segments.toList)
  · have eq : pf.orderEmbedded.segments.size = pf.segments.size := by
      simpa using perm.length_eq
    exact eq ▸ size

end ParsedFile
end JBIG2
