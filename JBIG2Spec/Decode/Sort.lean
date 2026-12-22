module

public import Init.Data.Array.QSort
import all Init.Data.Array.QSort.Basic
import Init.Data.Vector.Lemmas

/-!
# Preserving the order of page emission

Plan.md §§4–5 (C11), T.88 (08/2018) clause 8. Sorting by page-information
index commutes with abstracting pages. Following each partition also covers
tied keys without assuming stability or a well-formed input state.
-/

namespace JBIG2.Control

variable {α β : Type} {n : Nat} (f : α → β) (lt : β → β → Bool)

private theorem swap_map (xs : Vector α n) (i j : Nat) (hi : i < n) (hj : j < n) :
    (xs.map f).swap i j hi hj = (xs.swap i j hi hj).map f := by
  ext k hk
  simp only [Vector.getElem_swap, Vector.getElem_map]
  simp only [apply_ite f]

private theorem loop_map (lo hi : Nat) (hhi : hi < n) (p : α) (xs : Vector α n)
    (i k : Nat) (ilo : lo ≤ i) (ik : i ≤ k) (w : k ≤ hi) :
    Array.qpartition.loop lt lo hi hhi (f p) (xs.map f) i k ilo ik w =
      Prod.map id (Vector.map f)
        (Array.qpartition.loop (fun x y => lt (f x) (f y)) lo hi hhi p xs i k ilo ik w) := by
  induction xs, i, k, ilo, ik, w using
      Array.qpartition.loop.induct (fun x y => lt (f x) (f y)) lo hi hhi p with
  | case1 _ _ _ _ _ _ h ht ih | case2 _ _ _ _ _ _ h ht ih =>
    unfold Array.qpartition.loop
    simp only [h, ↓reduceDIte, Vector.getElem_map, ht, ↓reduceIte, swap_map]
    exact ih
  | case3 _ _ _ _ _ _ h =>
    unfold Array.qpartition.loop
    simp only [h, ↓reduceDIte, swap_map]
    rfl

private theorem partition_map (xs : Vector α n) (lo hi : Nat) (w : lo ≤ hi)
    (hlo : lo < n) (hhi : hi < n) :
    Array.qpartition (xs.map f) lt lo hi w hlo hhi =
      Prod.map id (Vector.map f)
        (Array.qpartition xs (fun x y => lt (f x) (f y)) lo hi w hlo hhi) := by
  simp only [Array.qpartition, Vector.getElem_map, swap_map, ← apply_ite (Vector.map f), loop_map]

private theorem sort_map (xs : Vector α n) (lo hi : Nat) (w : lo ≤ hi)
    (hlo : lo < n) (hhi : hi < n) :
    Array.qsort.sort lt (xs.map f) lo hi w hlo hhi =
      (Array.qsort.sort (fun x y => lt (f x) (f y)) xs lo hi w hlo hhi).map f := by
  induction xs, lo, hi, w, hlo, hhi using
      Array.qsort.sort.induct (fun x y => lt (f x) (f y)) with
  | case1 _ _ _ _ _ _ h _ _ _ he ht =>
    unfold Array.qsort.sort
    simp only [h, ↓reduceDIte, partition_map, he, Prod.map, id, ht]
  | case2 _ _ _ _ _ _ h _ _ _ he ht ih1 _ ih2 =>
    unfold Array.qsort.sort
    simp only [h, ↓reduceDIte, partition_map, he, Prod.map, id, ht, ih1, ih2]
  | case3 _ _ _ _ _ _ h =>
    unfold Array.qsort.sort
    simp only [h, ↓reduceDIte]

private theorem sort_vector {γ : Type} (xs : Vector γ n) (cmp : γ → γ → Bool) :
    xs.toArray.qsort cmp = if h : n = 0 then xs.toArray else
      (Array.qsort.sort cmp xs 0 (n-1)).toArray := by
  obtain ⟨xs, rfl⟩ := xs
  simp [Array.qsort, Array.toVector]

/-- Sorting after abstraction gives exactly the abstraction of the sort
using the pulled-back comparison, including its handling of equal keys. -/
public theorem qsort_map (xs : Array α) :
    (xs.map f).qsort lt = (xs.qsort (fun x y => lt (f x) (f y))).map f := by
  have aux {n : Nat} (ys : Vector α n) :
      (ys.map f).toArray.qsort lt =
        (ys.toArray.qsort (fun x y => lt (f x) (f y))).map f := by
    rw [sort_vector, sort_vector]
    split
    · rfl
    · rw [sort_map]
      rfl
  exact aux xs.toVector

end JBIG2.Control
