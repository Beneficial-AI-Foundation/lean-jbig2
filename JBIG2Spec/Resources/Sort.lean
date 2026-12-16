import JBIG2.EmbeddedOrder
import JBIG2Spec.Resources.Parse
import JBIG2Spec.Resources.Merge

/-!
# Ordering the embedded segment array (Plan §4 S3, T.88 D.3)

Count array conversion, sorting and reconstruction independently of the
number of ties. Segment descriptors are moved as references. Payload bytes
and header lists remain shared. Work counts logical visits, allocations
count list cells and reserved array slots, excluding runtime overhead.
-/

namespace JBIG2.Resources

variable {α : Type}

/-- Array.toListImpl visits the array from the end, consing each element. -/
def orderList (a : Array α) : Nat × List α :=
  a.foldr (fun x m => (m.1+1,x::m.2)) (0,[])

/-- Exactly one cons per element. -/
theorem orderList_eq (a : Array α) : orderList a = (a.size,a.toList) := by
  unfold orderList
  rw [← Array.foldr_toList, ← Array.length_toList]
  induction a.toList with
  | nil => rfl
  | cons x xs ih => rw [List.foldr_cons,ih]; rfl

/-- List.toArrayImpl uses a length scan and a push loop. -/
def orderPush : List α → Array α → Nat × Array α
  | [],a => (0,a)
  | x::xs,a =>
    let m := orderPush xs (a.push x)
    (m.1+1,m.2)

/-- Every push of the actual worker is charged. -/
theorem orderPush_eq (xs : List α) (a : Array α) :
    orderPush xs a = (xs.length,xs.toArrayAux a) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => rw [orderPush, List.toArrayAux, ih]; rfl

/-- The reserved array receives exactly its requested number of entries. -/
theorem orderArray_eq (xs : List α) :
    orderPush xs (Array.mkEmpty xs.length) = (xs.length,xs.toArray) := by
  rw [orderPush_eq]
  congr 1
  apply Array.toList_inj.mp
  simp

/-- Full ordering trace, with zero conversions in the standalone case. -/
structure OrderMeter where
  /-- Ordered file with unchanged metadata. -/
  out : ParsedFile
  /-- Segment-number comparisons. -/
  comparisons : Nat
  /-- All ordering and conversion work. -/
  work : Nat
  /-- Cumulative logical list cells. -/
  lists : Nat
  /-- Output array reservation. -/
  slots : Nat

/-- Segment array length and all checked header bounds survive ordering. -/
theorem SegmentsFit.order {L : Limits} {pf : ParsedFile} (fit : SegmentsFit L pf.segments) :
    SegmentsFit L pf.orderEmbedded.segments ∧
      pf.orderEmbedded.segments.size = pf.segments.size := by
  have perm := pf.orderEmbedded_perm
  have size : pf.orderEmbedded.segments.size = pf.segments.size := by
    simpa using perm.length_eq
  refine ⟨⟨by rw [size]; exact fit.1,?_⟩,size⟩
  intro s hs
  apply fit.2
  simpa using perm.mem_iff.mp (by simpa using hs : s ∈ pf.orderEmbedded.segments.toList)

/-- Every sublist with tied segment numbers survives in its original order. -/
theorem order_ties (pf : ParsedFile) (n : Nat) {xs : List Segment}
    (sub : xs.Sublist pf.segments.toList) (ties : ∀ s ∈ xs, s.header.number = n) :
    xs.Sublist pf.orderEmbedded.segments.toList := by
  unfold ParsedFile.orderEmbedded
  split
  · dsimp only
    apply EmbeddedOrder.sort_stable _ sub
    suffices ∀ ys : List Segment, (∀ s ∈ ys, s.header.number = n) → EmbeddedOrder.Ordered ys from this xs ties
    intro ys
    unfold EmbeddedOrder.Ordered
    induction ys with
    | nil => exact fun _ => List.Pairwise.nil
    | cons a ys ih =>
      intro h
      rw [List.pairwise_cons]
      refine ⟨?_, ih (fun s hs => h s (List.mem_cons_of_mem _ hs))⟩
      intro b hb
      rw [h a (by simp), h b (List.mem_cons_of_mem _ hb)]
      exact Nat.le_refl _
  · exact sub


private def byNumber (a b : Segment) : Bool :=
  decide (a.header.number ≤ b.header.number)

/-- Count one header dispatch, a right fold, the runtime merge sort
and the length scan and pushes used to construct the output array. -/
def meteredOrder (pf : ParsedFile) : OrderMeter :=
  match pf.header with
  | some _ => ⟨pf,0,1,0,0⟩
  | none =>
    let a := orderList pf.segments
    let s := meteredMergeSort byNumber a.2
    let z := orderPush s.out (Array.mkEmpty s.out.length)
    ⟨{pf with segments := z.2},s.comparisons,1+a.1+s.work+s.out.length+z.1,
      a.1+s.cells,s.out.length⟩

/-- Work, including both conversion passes, for a checked count N. -/
def orderWork (N : Nat) := 5 + 4*N + 12*sortVolume N

/-- Temporary list cells including the initial array fold. -/
def orderCells (N : Nat) := 2*N + 4*sortVolume N

/-- All segment arrays, whether or not precedence, uniqueness or
reference validity holds. The standalone branch returns its original array. -/
theorem meteredOrder_eq (pf : ParsedFile) :
    let m := meteredOrder pf
    let n := pf.segments.size
    m.out = pf.orderEmbedded ∧ m.comparisons ≤ sortVolume n ∧
    m.work ≤ orderWork n ∧ m.lists ≤ orderCells n ∧ m.slots ≤ n ∧
    m.out.segments.size = n := by
  unfold meteredOrder ParsedFile.orderEmbedded
  dsimp only
  cases pf.header with
  | some hd =>
    exact ⟨rfl,Nat.zero_le _,by dsimp only [orderWork]; omega,
      Nat.zero_le _,Nat.zero_le _,rfl⟩
  | none =>
    obtain ⟨e,len,c,_,w,l⟩ := meteredMergeSort_eq byNumber pf.segments.toList
    rw [Array.length_toList] at len c w l
    have out : (meteredMergeSort byNumber pf.segments.toList).out =
        EmbeddedOrder.sort pf.segments.toList := e
    simp only [orderList_eq,orderArray_eq,List.size_toArray]
    refine ⟨?_,c,?_,?_,Nat.le_of_eq len,len⟩
    · rw [out]
    · unfold orderWork; omega
    · unfold orderCells; omega

/-- Ordering after successful parsing. Size, individual header bounds
and input range proofs continue to hold at the graph validator. -/
structure OrderBound (L : Limits) (inp : Input) (pf : ParsedFile) : Prop where
  /-- The measured result is the actual normalized file. -/
  eq : (meteredOrder pf).out = pf.orderEmbedded
  /-- Includes ties. -/
  comparisons : (meteredOrder pf).comparisons ≤ sortVolume L.maxSegments
  /-- Worker calls and element visits. -/
  work : (meteredOrder pf).work ≤ orderWork L.maxSegments
  /-- All temporary list cells. -/
  lists : (meteredOrder pf).lists ≤ orderCells L.maxSegments
  /-- Final array reservation. -/
  slots : (meteredOrder pf).slots ≤ L.maxSegments
  /-- Number of descriptors, including repeated segment numbers. -/
  size : pf.orderEmbedded.segments.size = pf.segments.size
  /-- Size and reference bounds for validation. -/
  headers : SegmentsFit L pf.orderEmbedded.segments
  /-- Both source buffers and original byte ranges are preserved. -/
  ranges : ∀ s ∈ pf.orderEmbedded.segments, s.Fits inp

/-- Both embedded buffers share a single checked segment budget. -/
theorem order_bound {L : Limits} {inp : Input} {pf : ParsedFile}
    (ok : parseEmbedded L inp = .ok pf) : OrderBound L inp pf := by
  have before := (parseEmbedded_bound L inp).success pf ok
  obtain ⟨fit,size⟩ := SegmentsFit.order (pf := pf) before
  obtain ⟨e,c,w,l,s,_⟩ := meteredOrder_eq pf
  have count := before.1
  have vol := sortVolume_mono count
  refine ⟨e,Nat.le_trans c vol,?_,?_,Nat.le_trans s count,size,fit,
    (ParsedFile.orderEmbedded_spec ok).1⟩
  · unfold orderWork at w ⊢
    omega
  · unfold orderCells at l ⊢
    omega

end JBIG2.Resources
