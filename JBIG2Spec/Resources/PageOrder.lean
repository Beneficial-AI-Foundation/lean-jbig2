import JBIG2Spec.Resources.Buffers
import JBIG2Spec.Resources.QSort

/-!
# Open-page ordering before emission (Plan §4 S3, T.88 clause 8)

Charge two array reservations and one logical visit per map entry and
per projection. In addition to quicksort's own ticks, allow copying every
slot on every tick, even when the array can be updated in place. Array
elements retain bitmap references, with no new packed bitmap allocations.
-/

namespace JBIG2.Resources

open Control

private def byIndex (a b : OpenPage) : Bool := a.index < b.index

/-- The exact quicksort expression used by Control.emitAll. -/
def orderedPages (st : State) : Array OpenPage :=
  (st.opened.toArray.map (·.2)).qsort byIndex

/-- Follow the production fold in order, preserving the first error. -/
theorem emitAll_order (L : Limits) (st : State) (offset : Nat) (stages : Stages) :
    emitAll L st offset stages =
      (orderedPages st).toList.foldlM (fun t op => emitPage L t op offset stages)
        {st with opened := ∅, buffered := 0} := by
  rw [Array.foldlM_toList]
  rfl

/-- Logical work and cumulative slot requests before the first emission. -/
structure PageOrderMeter where
  out : Array OpenPage
  work : Nat
  slots : Nat

/-- The map fold reserves the map cardinality and the projection reserves
the size of the resulting array. Each swap can copy the entire array. -/
def meterPageOrder (st : State) : PageOrderMeter :=
  let entries := st.opened.toArray
  let xs := entries.map (·.2)
  let steps := qsortWork xs byIndex
  let slots := st.opened.size + entries.size + steps * xs.size
  ⟨xs.qsort byIndex,slots + steps,slots⟩

/-- Cumulative array slots, including conservative full-copy charges. -/
def pageOrderSlots (n : Nat) := n + n + qsortBudget n * n

/-- Work including those potential copies. -/
def pageOrderWork (n : Nat) := pageOrderSlots n + qsortBudget n

/-- No assumptions on keys, ties or the pre-existing page state. -/
theorem meterPageOrder_bound {st : State} {n : Nat} (cap : st.opened.size ≤ n) :
    (meterPageOrder st).out = orderedPages st ∧
    (meterPageOrder st).work ≤ pageOrderWork n ∧
    (meterPageOrder st).slots ≤ pageOrderSlots n := by
  let xs := st.opened.toArray.map (·.2)
  have size : xs.size ≤ n := by simpa [xs] using cap
  have ticks := Nat.le_trans (qsort_bound xs byIndex).2 (qsortBudget_mono size)
  have slots : (meterPageOrder st).slots ≤ pageOrderSlots n :=
    Nat.add_le_add (Nat.add_le_add cap (by simpa using cap)) (Nat.mul_le_mul ticks size)
  exact ⟨rfl,Nat.add_le_add slots ticks,slots⟩

/-- Each open entry is folded exactly once, even when indices coincide. -/
theorem orderedPages_perm (st : State) :
    (orderedPages st).toList.Perm (st.opened.toList.map Prod.snd) := by
  have perm := (qsort_bound (st.opened.toArray.map (·.2)) byIndex).1.toList
  rw [Array.toList_map,Std.HashMap.toList_toArray] at perm
  exact perm

/-- The fold sees the original cardinality and exactly the original sum
of live packed buffers. -/
theorem orderedPages_totals (st : State) :
    (orderedPages st).size = st.opened.size ∧
    ((orderedPages st).toList.map openBytes).sum = bufferBytes st := by
  have p := orderedPages_perm st
  constructor
  · simpa using p.length_eq
  · simpa [bufferBytes,mapSum,Function.comp_def] using (p.map openBytes).sum_nat

/-- Pointwise predicates survive the conversion, projection and sort. -/
theorem orderedPages_all {st : State} {P : OpenPage → Prop}
    (valid : ∀ (p : Nat) op, st.opened[p]? = some op → P op) :
    ∀ op ∈ (orderedPages st).toList, P op := by
  intro op mem
  obtain ⟨⟨k,v⟩,hit,rfl⟩ := List.mem_map.mp ((orderedPages_perm st).mem_iff.mp mem)
  exact valid k v (Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hit)

/-- Size, pending bytes and finish preconditions for the emission fold. -/
theorem BufferShape.orderedPages {st : State} {L : Limits} {n : Nat} (h : BufferShape L n st) :
    st.pages.size + (orderedPages st).toList.length ≤ n ∧
    ((orderedPages st).toList.map openBytes).sum ≤ st.buffered ∧
    ∀ op ∈ (orderedPages st).toList, PageInv L op.state := by
  obtain ⟨size,bytes⟩ := orderedPages_totals st
  rw [Array.length_toList,size,bytes]
  exact ⟨h.size,h.sum,orderedPages_all (fun p op hit => (h.valid p op hit).2)⟩

end JBIG2.Resources
