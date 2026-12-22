module

public import Init.Data.Array.QSort
public import Init.Data.Vector.Perm
import all Init.Data.Array.QSort.Basic

/-!
# Resource trace of the Lean array quicksort (Plan §4 S3, T.88 clause 8)

Follow the partition and sort workers in Init.Data.Array.QSort.Basic.
Count each sort dispatch, three pivot comparisons, each loop test, key
comparison and swap, and the test for a partition ending at the upper
endpoint. Each tick can cover at most one swap, hence at most one
full-length array copy. The bound applies even to tied or unordered keys.
-/

namespace JBIG2.Resources

variable {α : Type} {n : Nat} (lt : α → α → Bool)

private def loopCost (lo hi : Nat) (hhi : hi < n) (p : α) (xs : Vector α n)
    (i k : Nat) (ilo : lo ≤ i) (ik : i ≤ k) (_w : k ≤ hi) : Nat :=
  if h : k < hi then
    if lt xs[k] p then
      3 + loopCost lo hi hhi p (xs.swap i k) (i+1) (k+1) (by omega) (by omega) h
    else 2 + loopCost lo hi hhi p xs i (k+1) ilo (by omega) h
  else 2
termination_by hi - k

private theorem loop_bound (lo hi : Nat) (hhi : hi < n) (p : α) (xs : Vector α n)
    (i k : Nat) (ilo : lo ≤ i) (ik : i ≤ k) (w : k ≤ hi) :
    (Array.qpartition.loop lt lo hi hhi p xs i k ilo ik w).2.Perm xs ∧
    loopCost lt lo hi hhi p xs i k ilo ik w ≤ 3 * (hi-k) + 2 := by
  induction xs, i, k, ilo, ik, w using Array.qpartition.loop.induct lt lo hi hhi p with
  | case1 _ _ _ _ _ _ h ht ih =>
    unfold Array.qpartition.loop loopCost
    simp only [h,↓reduceDIte,ht,↓reduceIte]
    exact ⟨ih.1.trans (Vector.swap_perm ..),by omega⟩
  | case2 _ _ _ _ _ _ h ht ih =>
    unfold Array.qpartition.loop loopCost
    simp only [h,↓reduceDIte,ht,Bool.false_eq_true,↓reduceIte]
    exact ⟨ih.1,by omega⟩
  | case3 _ _ _ _ _ _ h =>
    unfold Array.qpartition.loop loopCost
    simp only [h,↓reduceDIte]
    exact ⟨Vector.swap_perm ..,by omega⟩

private def partitionCost (xs : Vector α n) (lo hi : Nat) (w : lo ≤ hi)
    (hlo : lo < n) (hhi : hi < n) : Nat :=
  let mid := (lo+hi)/2
  let a := lt xs[mid] xs[lo]
  let ys := if a then xs.swap lo mid else xs
  let b := lt ys[hi] ys[lo]
  let zs := if b then ys.swap lo hi else ys
  let c := lt zs[mid] zs[hi]
  let vs := if c then zs.swap mid hi else zs
  3 + a.toNat + b.toNat + c.toNat + loopCost lt lo hi hhi vs[hi] vs lo lo (Nat.le_refl _) (Nat.le_refl _) w

private theorem swap_if (xs : Vector α n) (i j : Nat) (hi : i < n) (hj : j < n) (a : Bool) :
    (if a then xs.swap i j hi hj else xs).Perm xs := by
  split
  · exact Vector.swap_perm ..
  · exact Vector.Perm.refl _

private theorem partition_bound (xs : Vector α n) (lo hi : Nat) (w : lo ≤ hi)
    (hlo : lo < n) (hhi : hi < n) :
    (Array.qpartition xs lt lo hi w hlo hhi).2.Perm xs ∧
    partitionCost lt xs lo hi w hlo hhi ≤ 3 * n + 8 := by
  let mid := (lo+hi)/2
  have hm : mid < n := by unfold mid; omega
  let a := lt xs[mid] xs[lo]
  let ys := if a then xs.swap lo mid else xs
  let b := lt ys[hi] ys[lo]
  let zs := if b then ys.swap lo hi else ys
  let c := lt zs[mid] zs[hi]
  let vs := if c then zs.swap mid hi else zs
  obtain ⟨perm,cost⟩ := loop_bound lt lo hi hhi vs[hi] vs lo lo (Nat.le_refl _) (Nat.le_refl _) w
  refine ⟨perm.trans ((swap_if zs mid hi hm hhi c).trans ((swap_if ys lo hi hlo hhi b).trans
    (swap_if xs lo mid hlo hm a))),?_⟩
  change 3 + a.toNat + b.toNat + c.toNat + loopCost lt lo hi hhi vs[hi] vs lo lo _ _ w ≤ _
  have le (v : Bool) : v.toNat ≤ 1 := by cases v <;> decide
  have := le a
  have := le b
  have := le c
  omega

private def sortCost (xs : Vector α n) (lo hi : Nat) (w : lo ≤ hi)
    (hlo : lo < n) (hhi : hi < n) : Nat :=
  if h : lo < hi then
    let ⟨⟨mid,hmid⟩,ys⟩ := Array.qpartition xs lt lo hi
    let cost := 2 + partitionCost lt xs lo hi w hlo hhi
    if stop : mid ≥ hi then cost else
      cost + sortCost ys lo mid hmid.1 hlo (by omega) +
        sortCost (Array.qsort.sort lt ys lo mid) (mid+1) hi (by omega) (by omega) hhi
  else 1
termination_by hi - lo

private theorem sort_bound (xs : Vector α n) (lo hi : Nat) (w : lo ≤ hi)
    (hlo : lo < n) (hhi : hi < n) :
    (Array.qsort.sort lt xs lo hi w hlo hhi).Perm xs ∧
    sortCost lt xs lo hi w hlo hhi ≤ (hi-lo) * (3*n+11) + 1 := by
  induction xs, lo, hi, w, hlo, hhi using Array.qsort.sort.induct lt with
  | case1 xs lo hi w hlo hhi h mid hmid ys eq stop =>
    obtain ⟨perm,cost⟩ := partition_bound lt xs lo hi w hlo hhi
    rw [eq] at perm
    unfold Array.qsort.sort sortCost
    simp only [h,↓reduceDIte,eq,stop]
    have := Nat.mul_le_mul_right (3*n+11) (show 1 ≤ hi-lo by omega)
    rw [Nat.one_mul] at this
    exact ⟨perm,by omega⟩
  | case2 xs lo hi w hlo hhi h mid hmid ys eq stop left _ right =>
    obtain ⟨perm,cost⟩ := partition_bound lt xs lo hi w hlo hhi
    rw [eq] at perm
    unfold Array.qsort.sort sortCost
    simp only [h,↓reduceDIte,eq,stop]
    refine ⟨right.1.trans (left.1.trans perm),?_⟩
    have len : hi-lo = (mid-lo) + (hi-(mid+1)) + 1 := by omega
    rw [len,Nat.succ_mul,Nat.add_mul]
    omega
  | case3 _ _ _ _ _ _ h =>
    unfold Array.qsort.sort sortCost
    simp only [h,↓reduceDIte]
    exact ⟨Vector.Perm.refl _,Nat.le_add_left ..⟩

/-- Ticks for the full array including the empty-array dispatch. -/
public def qsortWork (xs : Array α) (cmp : α → α → Bool) : Nat :=
  if h : xs.size = 0 then 1 else
    1 + sortCost cmp xs.toVector 0 (xs.size-1) (by omega) (by omega) (by omega)

/-- Each recursive split reduces the sum of interval differences by one. -/
public def qsortBudget (n : Nat) := 2 + n * (3*n + 11)

/-- The production quicksort preserves the multiset and fits a quadratic
worst-case trace. The trace bounds the number of potential array copies. -/
public theorem qsort_bound (xs : Array α) (cmp : α → α → Bool) :
    (xs.qsort cmp).Perm xs ∧ qsortWork xs cmp ≤ qsortBudget xs.size := by
  simp only [Array.qsort,qsortWork,qsortBudget,Nat.min_self,Nat.min_eq_left (Nat.zero_le _),
    Nat.max_eq_right (Nat.zero_le _)]
  split
  · exact ⟨Array.Perm.refl _,by omega⟩
  · obtain ⟨perm,cost⟩ := sort_bound cmp xs.toVector 0 (xs.size-1) (by omega) (by omega) (by omega)
    have := Nat.mul_le_mul_right (3*xs.size+11) (show xs.size-1-0 ≤ xs.size by omega)
    exact ⟨perm.toArray,by omega⟩

/-- Lift the interval budget to the cap on open pages. -/
public theorem qsortBudget_mono {a b : Nat} (ab : a ≤ b) : qsortBudget a ≤ qsortBudget b :=
  Nat.add_le_add_left (Nat.mul_le_mul ab (Nat.add_le_add_right (Nat.mul_le_mul_left _ ab) _)) _

end JBIG2.Resources
