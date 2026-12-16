module

import all Init.Data.List.Sort.Impl
public import Init

public section

/-!
# Embedded segment order (Plan §4 S3, T.88 D.3)

Follow the pinned compiler simplification List.mergeSort_eq_mergeSortTR₂
(in List.MergeSort.Internal). The two mutually recursive orientations split
at different halves on odd lengths. Count actual comparisons, reversed
split cells and sort calls. The bounds include equal keys and repeated
descriptors. All list cells and array slots hold shared segment descriptors.
-/

namespace JBIG2.Resources

open List.MergeSort.Internal

variable {α : Type}

/-- Count the final reverse onto the untouched suffix of a merge. -/
def countedReverse : List α → List α → Nat × List α
  | [],ys => (0,ys)
  | x::xs,ys =>
    let m := countedReverse xs (x::ys)
    (m.1+1,m.2)

/-- The suffix is shared and exactly one cell is pushed per accumulator element. -/
theorem countedReverse_eq (xs ys : List α) :
    countedReverse xs ys = (xs.length,List.reverseAux xs ys) := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih => simp only [countedReverse,ih,List.reverseAux,List.length_cons]

/-- The actual comparison count, final reverse length and output of mergeTR.go. -/
def countedMerge (le : α → α → Bool) :
    List α → List α → List α → Nat × Nat × List α
  | [],ys,a => (0,countedReverse a ys)
  | xs,[],a => (0,countedReverse a xs)
  | x::xs,y::ys,a =>
    let m := if le x y then countedMerge le xs (y::ys) (x::a)
      else countedMerge le (x::xs) ys (y::a)
    (m.1+1,m.2)

/-- Each comparison consumes one element and adds it to the accumulator. -/
private theorem countedMerge_eq (le : α → α → Bool) (xs ys a : List α) :
    let m := countedMerge le xs ys a
    m.2.2 = mergeTR.go le xs ys a ∧ m.1 ≤ xs.length + ys.length ∧
    m.2.1 = a.length + m.1 := by
  dsimp only
  induction xs generalizing ys a with
  | nil => simp [countedMerge,mergeTR.go,countedReverse_eq]
  | cons x xs ih =>
    induction ys generalizing a with
    | nil => simp [countedMerge,mergeTR.go,countedReverse_eq]
    | cons y ys ih' =>
      rw [countedMerge, mergeTR.go]
      split
      · obtain ⟨e,c,r⟩ := ih (y::ys) (x::a)
        simp only [List.length_cons] at c r ⊢
        exact ⟨e,by omega,by omega⟩
      · obtain ⟨e,c,r⟩ := ih' (y::a)
        simp only [List.length_cons] at c r ⊢
        exact ⟨e,by omega,by omega⟩

/-- The split worker pushes just the first block in reverse order. -/
def countedSplit : List α → Nat → List α → Nat × List α × List α
  | x::xs,n+1,a =>
    let s := countedSplit xs n (x::a)
    (s.1+1,s.2)
  | xs,_,a => (0,a,xs)

/-- Bridge to both splitRevInTwo workers, including the size-zero case. -/
private theorem countedSplit_eq (xs : List α) (n : Nat) (a : List α) :
    countedSplit xs n a = (min n xs.length,splitRevAt.go xs n a) := by
  induction xs generalizing n a with
  | nil => simp [countedSplit,splitRevAt.go]
  | cons x xs ih =>
    cases n with
    | zero => simp [countedSplit,splitRevAt.go]
    | succ n =>
      rw [countedSplit, splitRevAt.go, ih]
      simp only [List.length_cons, Nat.succ_min_succ]

/-- Count exactly the actual split worker used by the two sort orientations. -/
theorem countedSplit_at (xs : List α) (k : Nat) (hk : k ≤ xs.length) :
    countedSplit xs k [] = (k,splitRevAt k xs) := by
  rw [countedSplit_eq,Nat.min_eq_left hk]
  rfl

/-- One accumulator reversal per merge, with exactly as many cells as
comparisons. No order or distinctness hypothesis on the comparator. -/
theorem countedMerge_bound (le : α → α → Bool) (xs ys : List α) :
    let m := countedMerge le xs ys []
    m.2.2 = mergeTR xs ys le ∧ m.1 ≤ xs.length + ys.length ∧
    m.2.1 = m.1 ∧ m.2.2.length = xs.length + ys.length := by
  obtain ⟨e,w,c⟩ := countedMerge_eq le xs ys []
  change (countedMerge le xs ys []).2.2 = mergeTR xs ys le at e
  refine ⟨e,w,by simpa using c,?_⟩
  rw [e,← merge_eq_mergeTR,List.length_merge]

/-- Trace counters for both sort orientations. -/
structure MergeTrace (α : Type) where
  /-- Result after merging. -/
  out : List α
  /-- Calls to the comparison function. -/
  comparisons : Nat
  /-- Number of cons operations splitting blocks. -/
  splits : Nat
  /-- Recursive sort entries, including leaves. -/
  nodes : Nat

private def joinSort (le : α → α → Bool) (k : Nat) (a b : MergeTrace α) : MergeTrace α :=
  let m := countedMerge le a.out b.out []
  ⟨m.2.2,a.comparisons+b.comparisons+m.1,a.splits+b.splits+k,a.nodes+b.nodes+1⟩

/-- Trace invariant with a depth budget. -/
private def SortInv (n d : Nat) (m : MergeTrace α) (ys : List α) : Prop :=
  m.out = ys ∧ m.out.length = n ∧ m.comparisons ≤ n*d ∧
    m.splits ≤ n*d ∧ m.nodes ≤ 1+2*(n*d)

private theorem joinSort_bound {a b : MergeTrace α} {xs ys : List α} {n l r d k : Nat}
    (le : α → α → Bool) (left : SortInv l d a xs) (right : SortInv r d b ys)
    (sum : l+r = n) (pos : 1 ≤ n) (split : k ≤ n) :
    SortInv n (d+1) (joinSort le k a b) (mergeTR xs ys le) := by
  obtain ⟨rfl,la,ca,sa,na⟩ := left
  obtain ⟨rfl,lb,cb,sb,nb⟩ := right
  obtain ⟨eq,c,_,h⟩ := countedMerge_bound le a.out b.out
  have arith : n*(d+1) = l*d+r*d+n := by rw [Nat.mul_succ,← Nat.add_mul,sum]
  unfold SortInv joinSort
  dsimp only
  exact ⟨eq,by omega,by omega,by omega,by omega⟩

private abbrev SizedList (α : Type) (n : Nat) := {l : List α // l.length = n}

/-- Depth-indexed interpreter. Under the cover n ≤ 2^d, the zero-depth
case has at most one element. Both nontrivial branches use the same
split and merge operations as the compiler replacement. -/
private def sortRun (le : α → α → Bool) :
    Nat → Bool → {n : Nat} → SizedList α n → MergeTrace α
  | 0,_,_,l => ⟨l.1,0,0,1⟩
  | _+1,_,0,l => ⟨l.1,0,0,1⟩
  | _+1,_,1,l => ⟨l.1,0,0,1⟩
  | d+1,false,n+2,l =>
    let s := splitRevInTwo l
    let k := (countedSplit l.1 ((n+2+1)/2) []).1
    joinSort le k (sortRun le d true s.1) (sortRun le d false s.2)
  | d+1,true,n+2,l =>
    let s := splitRevInTwo' l
    let k := (countedSplit l.1 ((n+2)/2) []).1
    joinSort le k (sortRun le d true s.2) (sortRun le d false s.1)

private def actualRun (le : α → α → Bool) (rev : Bool) {n : Nat} (l : SizedList α n) : List α :=
  if rev then mergeSortTR₂.run' le l else mergeSortTR₂.run le l

private theorem sortRun_bound (le : α → α → Bool) (d : Nat) (rev : Bool)
    {n : Nat} (l : SizedList α n) (cover : n ≤ 2^d) :
    SortInv n d (sortRun le d rev l) (actualRun le rev l) := by
  induction d generalizing rev n with
  | zero =>
    obtain ⟨xs,len⟩ := l
    subst n
    match xs with
    | [] | [_] => cases rev <;> simp [SortInv,sortRun,actualRun,mergeSortTR₂.run,mergeSortTR₂.run']
    | _::_::_ => simp only [List.length_cons] at cover; omega
  | succ d ih =>
    cases n with
    | zero =>
      obtain ⟨xs,len⟩ := l
      obtain rfl := List.eq_nil_of_length_eq_zero len
      cases rev <;> simp [SortInv,sortRun,actualRun,mergeSortTR₂.run,mergeSortTR₂.run']
    | succ n =>
      cases n with
      | zero =>
        obtain ⟨xs,len⟩ := l
        obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp len
        cases rev <;> simp [SortInv,sortRun,actualRun,mergeSortTR₂.run,mergeSortTR₂.run']
      | succ n =>
        rw [Nat.pow_succ] at cover
        have len := l.2
        cases rev with
        | false =>
          rw [sortRun]
          simp only [actualRun,Bool.false_eq_true,↓reduceIte]
          rw [mergeSortTR₂.run]
          let s := splitRevInTwo l
          exact joinSort_bound le (ih true s.1 (by omega)) (ih false s.2 (by omega))
            (by omega) (by omega) (by rw [countedSplit_at _ _ (by omega)]; dsimp only; omega)
        | true =>
          rw [sortRun]
          simp only [actualRun,↓reduceIte]
          rw [mergeSortTR₂.run']
          let s := splitRevInTwo' l
          exact joinSort_bound le (ih true s.2 (by omega)) (ih false s.1 (by omega))
            (by omega) (by omega) (by rw [countedSplit_at _ _ (by omega)]; dsimp only; omega)

/-- Volume for n items under a logarithmic depth cover. -/
def sortVolume (n : Nat) := n * (n.log2 + 1)

/-- Use a sufficient depth without changing a single split or comparison. -/
def meteredMergeSort (le : α → α → Bool) (xs : List α) : MergeTrace α :=
  sortRun le (xs.length.log2+1) false ⟨xs,rfl⟩

/-- One initial length scan, a sort dispatch, and up to three terminal
branches per node (split, merge, reverse). A comparison charges the
comparison itself, the accumulator step and its final reverse step. -/
def MergeTrace.work (m : MergeTrace α) :=
  m.out.length + 4*m.nodes + m.splits + 3*m.comparisons

/-- Logical cons allowance. Charge the singleton leaves, each split cell
and three cells per comparison (accumulator, reconstruction of the
unconsumed head, and reverse). The untouched suffix is shared. -/
def MergeTrace.cells (m : MergeTrace α) :=
  m.out.length + m.splits + 3*m.comparisons

/-- Erasure follows the actual csimp replacement, for any comparison
function. In particular a tie neither loses an element nor adds a pass. -/
theorem meteredMergeSort_eq (le : α → α → Bool) (xs : List α) :
    let m := meteredMergeSort le xs
    m.out = xs.mergeSort le ∧ m.out.length = xs.length ∧
    m.comparisons ≤ sortVolume xs.length ∧ m.splits ≤ sortVolume xs.length ∧
    m.work ≤ xs.length + 4 + 12 * sortVolume xs.length ∧
    m.cells ≤ xs.length + 4 * sortVolume xs.length := by
  have cover : xs.length ≤ 2^(xs.length.log2+1) := by
    by_cases h : xs.length = 0
    · rw [h]; exact Nat.zero_le _
    exact Nat.le_of_lt ((Nat.log2_lt h).mp (Nat.lt_succ_self _))
  obtain ⟨e,h,c,s,k⟩ := sortRun_bound le (xs.length.log2+1) false ⟨xs,rfl⟩ cover
  rw [mergeSort_eq_mergeSortTR₂]
  refine ⟨e,h,c,s,?_,?_⟩ <;>
    dsimp only [MergeTrace.work,MergeTrace.cells,meteredMergeSort,sortVolume] <;> omega

/-- Monotonicity for use with a checked count. -/
theorem sortVolume_mono {n N : Nat} (h : n ≤ N) : sortVolume n ≤ sortVolume N := by
  have l : n.log2 ≤ N.log2 := by
    by_cases z : n = 0
    · rw [z]; exact Nat.zero_le _
    exact Nat.le_of_lt_succ ((Nat.log2_lt z).mpr (Nat.lt_of_le_of_lt h
      ((Nat.log2_lt (n := N) (by omega)).mp (Nat.lt_succ_self _))))
  exact Nat.mul_le_mul h (Nat.succ_le_succ l)

end JBIG2.Resources
