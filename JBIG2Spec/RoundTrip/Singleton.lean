module

public import Init.Data.Array.QSort
import all Init.Data.Array.QSort.Basic

/-!
# C12: ordering a single open page

Plan.md §§4–5, T.88 (08/2018) clause 8. Lean's quicksort stops at
a one-element interval without evaluating the comparison.
-/

namespace JBIG2.Encode.RoundTrip

/-- Sorting a singleton array preserves its sole element. -/
public theorem qsort_singleton {α : Type} (x : α) (lt : α → α → Bool) :
    #[x].qsort lt = #[x] := by
  simp [Array.qsort]
  unfold Array.qsort.sort
  simp

end JBIG2.Encode.RoundTrip
