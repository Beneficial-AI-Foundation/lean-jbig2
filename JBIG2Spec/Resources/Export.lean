import JBIG2.SymbolSegment

/-!
# Dictionary exports (Plan §4 S3, T.88 6.5.5, 6.5.10 and 7.4.2.2)

Track each IAEX attempt at its incoming state, including failure and the
first run for an empty dictionary. The caller supplies the source cost.
Count index pushes and bitmap reference slots, including a rejected final
array. Filtering does one indexed lookup per visited index. The bitmap
payloads are shared. The retained-byte bound counts them again, as the
decoder does. These are logical array slots, excluding runtime capacity.
-/

namespace JBIG2.Resources
open SymbolDict
open Spec.SymbolDict (exportRunLimit)

variable {σ : Type}

/-- An export loop outcome and its resource counts through the first error. -/
structure ExportTrace (σ : Type) where
  /-- Result with the final entropy state on success. -/
  result : Except Error (Array Nat × σ)
  /-- Calls to the integer source. -/
  calls : Nat
  /-- Sum of the source charges. -/
  cost : Nat
  /-- Logical slots appended by pushRange. -/
  pushed : Nat

private def ExportTrace.tick (c n : Nat) (t : ExportTrace σ) : ExportTrace σ :=
  ⟨t.result, t.calls + 1, t.cost + c, t.pushed + n⟩

/-- Charge each call to the actual integer source and record each accepted
true run. A run completing the total does not need an extra iteration. -/
def meteredExportLoop (src : Source σ) (charge : σ → Nat) (total : Nat) :
    Nat → Nat → Bool → Array Nat → σ → ExportTrace σ
  | 0, _, _, _, s =>
    let bound := exportRunLimit total
    ⟨.error (.limitExceeded .work .symbolDict (src.offset s) (bound+1) bound), 0, 0, 0⟩
  | fuel+1, index, cur, idx, s =>
    match src.value .iaex s with
    | .error e => ⟨.error e, 1, charge s, 0⟩
    | .ok (run, t) =>
      if run < 0 ∨ total < index + run.toNat then
        ⟨.error (.malformed .symbolDict (src.offset t) index 9), 1, charge s, 0⟩
      else
        let next := if cur then pushRange idx index run.toNat else idx
        let n := if cur then run.toNat else 0
        if index + run.toNat = total then ⟨.ok (next, t), 1, charge s, n⟩
        else ExportTrace.tick (charge s) n
          (meteredExportLoop src charge total fuel (index + run.toNat) (!cur) next t)

/-- The actual tail-recursive push loop appends the entire increasing interval. -/
theorem export_pushRange (idx : Array Nat) (index n : Nat) :
    (pushRange idx index n).toList = idx.toList ++ List.range' index n ∧
    (pushRange idx index n).size = idx.size + n := by
  induction n generalizing idx index with
  | zero => simp [pushRange]
  | succ n ih =>
    rw [pushRange]
    obtain ⟨a,b⟩ := ih (idx.push index) (index+1)
    rw [a,b]
    simp [List.range'_succ, Nat.add_assoc, Nat.add_comm 1]

private theorem advance {idx : Array Nat} {i : Nat}
    (h : idx.toList.Sublist (List.range i)) (n : Nat) (cur : Bool) :
    let next := if cur then pushRange idx i n else idx
    next.toList.Sublist (List.range (i+n)) ∧ next.size = idx.size + (if cur then n else 0) := by
  cases cur
  · exact ⟨h.trans (List.range_sublist.mpr (Nat.le_add_right ..)), rfl⟩
  · refine ⟨?_, (export_pushRange idx i n).2⟩
    simp only [↓reduceIte, (export_pushRange idx i n).1]
    have hr : List.range (i+n) = List.range i ++ List.range' i n := by
      simp only [List.range_eq_range']
      simpa using (List.range'_append (s := 0) (m := i) (n := n) (step := 1)).symm
    rw [hr]
    exact h.append (.refl _)

/-- No invalid run allocates indices. A valid run advances the index by at
least the slots it appends. The output indices form an ordered subsequence
of the full range, even with repeated zero runs. -/
theorem exportLoop_bound (src : Source σ) {charge : σ → Nat} {cap : Nat}
    (hc : ∀ s, charge s ≤ cap) (total fuel index : Nat) (cur : Bool) (idx : Array Nat) (s : σ)
    (hi : index ≤ total) (hx : idx.toList.Sublist (List.range index)) :
    let t := meteredExportLoop src charge total fuel index cur idx s
    t.result = exportLoop src total fuel index cur idx s ∧
    t.calls ≤ fuel ∧ t.cost ≤ t.calls * cap ∧ index + t.pushed ≤ total ∧
    ∀ out u, t.result = .ok (out,u) →
      out.toList.Sublist (List.range total) ∧ out.size = idx.size + t.pushed := by
  induction fuel generalizing index cur idx s with
  | zero => simp [meteredExportLoop, exportLoop, hi]
  | succ fuel ih =>
    rw [meteredExportLoop, exportLoop]
    cases hv : src.value .iaex s with
    | error e => simp [hi, hc]
    | ok v =>
      obtain ⟨run,u⟩ := v
      by_cases bad : run < 0 ∨ total < index + run.toNat
      · simp [bad, hi, hc]
      have le : index + run.toNat ≤ total := by omega
      have hn : (if cur then run.toNat else 0) ≤ run.toNat := by split <;> omega
      obtain ⟨sub,sz⟩ := advance hx run.toNat cur
      simp only [bad, ↓reduceIte]
      by_cases done : index + run.toNat = total
      · rw [done] at sub
        simp only [done, ↓reduceIte]
        simp [hc, sub, sz, Nat.le_trans (Nat.add_le_add_left hn index) le]
      obtain ⟨eq, calls, cost, pushes, out⟩ :=
        ih _ (!cur) _ u le sub
      simp only [done, ↓reduceIte, ExportTrace.tick, Nat.succ_mul]
      refine ⟨eq, Nat.succ_le_succ calls, Nat.add_le_add cost (hc s), by omega, ?_⟩
      intro a b h
      obtain ⟨ordered, size⟩ := out a b h
      exact ⟨ordered, by omega⟩

private theorem rangeSelect (a : Array Bitmap) (n : Nat) (hn : n ≤ a.size) :
    (List.range n).filterMap (a[·]?) = a.toList.take n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : n < a.size := hn
    rw [List.range_succ, List.filterMap_append, ih (by omega),
      List.take_succ_eq_append_getElem (by simpa)]
    simp [Array.getElem?_eq_getElem h]

private theorem selectLength (a : Array Bitmap) (idx : List Nat)
    (h : ∀ i ∈ idx, i < a.size) :
    (idx.filterMap (a[·]?)).length = idx.length := by
  induction idx with
  | nil => rfl
  | cons i is ih =>
    have hi := h i (by simp)
    have hs := ih (fun j hj => h _ (List.mem_cons_of_mem _ hj))
    simp [Array.getElem?_eq_getElem hi, hs]

/-- Each lookup succeeds for the indices generated by the loop. The retained
array contains an ordered subsequence of the input and new symbols. -/
theorem export_select (a : Array Bitmap) (idx : Array Nat)
    (h : idx.toList.Sublist (List.range a.size)) :
    let ex := idx.filterMap (a[·]?)
    ex.size = idx.size ∧ ex.toList.Sublist a.toList := by
  dsimp only
  rw [← Array.length_toList (xs := idx.filterMap _), Array.toList_filterMap]
  constructor
  · rw [selectLength a idx.toList (fun i hi => List.mem_range.mp (h.subset hi)),
      Array.length_toList]
  · have h' := h.filterMap (a[·]?)
    rw [rangeSelect a a.size (Nat.le_refl _), List.take_of_length_le (by simp)] at h'
    exact h'

/-- The shape and provenance of a completed dictionary, including both
the retained array and the intermediate bookkeeping arrays. -/
def ExportShape (p : Params) (st : Loop) (r : Result) : Prop :=
  r.exported.size = p.numExSyms ∧ r.exportIndices.size = p.numExSyms ∧
  p.numExSyms ≤ p.total ∧ r.exportIndices.toList.Sublist (List.range p.total) ∧
  r.exported.toList.Sublist st.syms.toList ∧ r.symbols = st.syms ∧
  r.numInputs = p.inputSymbols.size ∧ r.sizes = st.sizes ∧ r.newSymbols.size = p.numNewSyms

/-- Selection is charged even on an export count mismatch. -/
def meteredExportFinish (p : Params) (st : Loop) (idx : Array Nat) (off : Nat) :
    Except Error Result × Nat × Nat :=
  let ex := idx.filterMap (st.syms[·]?)
  let result := if ex.size = p.numExSyms then
    Except.ok (⟨ex, idx, st.syms, p.inputSymbols.size, st.sizes⟩ : Result)
    else .error (.malformed .symbolDict off ex.size 10)
  (result, idx.size, ex.size)

/-- Exact result and number of lookups. A dropped out-of-range index can
only shrink the array, even for arbitrary partial loop states. -/
theorem exportFinish_bound (p : Params) (st : Loop) (idx : Array Nat) (off : Nat) :
    let t := meteredExportFinish p st idx off
    t.1 = finish p st idx off ∧ t.2.1 = idx.size ∧ t.2.2 ≤ idx.size := by
  exact ⟨rfl, rfl, Array.size_filterMap_le⟩

/-- The completed height loop provides one entry per input or new symbol.
Consequently index slots and selected references have equal counts,
including on the count-mismatch branch. -/
theorem exportFinish_shape (p : Params) (st : Loop) (idx : Array Nat) (off : Nat)
    (hs : st.syms.size = p.total) (hx : idx.toList.Sublist (List.range p.total)) :
    let t := meteredExportFinish p st idx off
    t.2.2 = idx.size ∧ ∀ r, t.1 = .ok r → ExportShape p st r := by
  obtain ⟨eq,sub⟩ := export_select st.syms idx (hs.symm ▸ hx)
  refine ⟨eq, ?_⟩
  intro r hr
  change finish p st idx off = .ok r at hr
  simp only [finish] at hr
  split at hr
  · rename_i he
    cases hr
    have le := hx.length_le
    rw [Array.length_toList, List.length_range] at le
    refine ⟨he, eq.symm.trans he, by omega, hx, sub, rfl, rfl, rfl, ?_⟩
    simp [Result.newSymbols, hs, Params.total]
  · contradiction

/-- Final stage including both the index loop and the reference array. -/
structure ExportStage (σ : Type) where
  /-- Result including the entropy state. -/
  result : Except Error (Result × σ)
  /-- Number of attempted IAEX calls. -/
  calls : Nat
  /-- Sum of the costs of those calls. -/
  cost : Nat
  /-- Index slots appended. -/
  indices : Nat
  /-- Array lookups during selection. -/
  lookups : Nat
  /-- Shared bitmap reference slots produced by selection. -/
  selected : Nat

/-- Meter the decoder from the successful return of the height loop. -/
def meteredExports (p : Params) (src : Source σ) (charge : σ → Nat) (st : Loop) (s : σ) :
    ExportStage σ :=
  let t := meteredExportLoop src charge p.total (exportRunLimit p.total) 0 false #[] s
  match t.result with
  | .error e => ⟨.error e, t.calls, t.cost, t.pushed, 0, 0⟩
  | .ok (idx, u) =>
    let f := meteredExportFinish p st idx (src.offset u)
    ⟨f.1.map (·, u), t.calls, t.cost, t.pushed, f.2.1, f.2.2⟩

/-- Counts are bounded on every path, with no size premise on the incoming
symbol array. Only the stronger output property requires a full array. -/
theorem exports_bound (p : Params) (src : Source σ) {charge : σ → Nat} {cap : Nat}
    (hc : ∀ s, charge s ≤ cap) (st : Loop) (s : σ) :
    let t := meteredExports p src charge st s
    t.calls ≤ exportRunLimit p.total ∧ t.cost ≤ t.calls * cap ∧
    t.indices ≤ p.total ∧ t.lookups ≤ t.indices ∧ t.selected ≤ t.lookups ∧
    ∀ r u, t.result = .ok (r,u) → st.syms.size = p.total →
      ExportShape p st r ∧ t.indices = p.numExSyms ∧ t.selected = p.numExSyms := by
  obtain ⟨_,calls,cost,pushed,out⟩ := exportLoop_bound src hc p.total
    (exportRunLimit p.total) 0 false #[] s (Nat.zero_le _) (by simp)
  rw [Nat.zero_add] at pushed
  unfold meteredExports
  dsimp only
  split
  · exact ⟨calls, cost, pushed, Nat.zero_le _, Nat.le_refl _, by simp⟩
  · rename_i idx u h
    obtain ⟨hx,sz⟩ := out idx u h
    rw [Array.size_empty, Nat.zero_add] at sz
    obtain ⟨_,lk,le⟩ := exportFinish_bound p st idx (src.offset u)
    refine ⟨calls, cost, pushed, Nat.le_of_eq (lk.trans sz), lk.symm ▸ le, ?_⟩
    intro r v hr hs
    obtain ⟨sel,shape⟩ := exportFinish_shape p st idx (src.offset u) hs hx
    dsimp only at hr
    cases hf : (meteredExportFinish p st idx (src.offset u)).1 with
    | error e => simp [hf, Except.map] at hr
    | ok x =>
      simp [hf, Except.map] at hr
      obtain ⟨rfl,rfl⟩ := hr
      have sh := shape x hf
      have size : idx.size = p.numExSyms := by
        simp only [meteredExportFinish] at hf
        split at hf
        · rename_i he
          exact sel.symm.trans he
        · contradiction
      exact ⟨sh, sz.symm.trans size, sel.trans size⟩

/-- Link the meter to the exact result of the production procedure without
assuming successful exports. The height-loop premise identifies its boundary. -/
theorem decode_after_height (p : Params) (src : Source σ) (charge : σ → Nat) (s u : σ)
    (st : Loop)
    (h : heightLoop p src (Spec.SymbolDict.heightClassFuel p.numNewSyms)
      (Spec.SymbolDict.emptyClassLimit p.numNewSyms) 0 ⟨p.inputSymbols, #[], 0⟩ s = .ok (st,u)) :
    (meteredExports p src charge st u).result = SymbolDict.decode p src s := by
  -- Erasure does not depend on a bound for the charge.
  have eq : (meteredExportLoop src charge p.total (exportRunLimit p.total) 0 false #[] u).result =
      exportLoop src p.total (exportRunLimit p.total) 0 false #[] u := by
    clear h
    generalize exportRunLimit p.total = fuel
    generalize (0 : Nat) = i, false = flag, (#[] : Array Nat) = idx
    induction fuel generalizing i flag idx u with
    | zero => rfl
    | succ n ih =>
      rw [meteredExportLoop, exportLoop]
      cases src.value .iaex u with
      | error _ => rfl
      | ok pair =>
        obtain ⟨run,t⟩ := pair
        dsimp only
        split
        · rfl
        · split
          · rfl
          · exact ih _ _ _ _
  simp only [meteredExports, SymbolDict.decode, h, eq]
  cases exportLoop src p.total (exportRunLimit p.total) 0 false #[] u with
  | error _ => rfl
  | ok pair =>
    obtain ⟨idx,v⟩ := pair
    dsimp only
    rw [(exportFinish_bound p st idx (src.offset v)).1]
    cases finish p st idx (src.offset v) <;> rfl

private theorem sublistBytes {xs ys : List Bitmap} (h : xs.Sublist ys)
    (i j : Nat) (le : i ≤ j) :
    xs.foldl (fun n b => n + b.data.size) i ≤ ys.foldl (fun n b => n + b.data.size) j := by
  induction h generalizing i j with
  | slnil => exact le
  | cons a _ ih => exact ih i (j + a.data.size) (by omega)
  | cons_cons a _ ih => exact ih _ _ (Nat.add_le_add_right le a.data.size)

/-- The production retained-byte charge can use the whole available symbol
array as an upper bound. The same context charge occurs on both sides. -/
theorem ExportShape.retained {p : Params} {st : Loop} {r : Result}
    (h : ExportShape p st r) (contexts : Option SymbolContexts) :
    SymbolDictionary.bytes ⟨r.exported, contexts⟩ ≤
      SymbolDictionary.bytes ⟨st.syms, contexts⟩ := by
  have sub := h.2.2.2.2.1
  have le := sublistBytes sub 0 0 (Nat.le_refl _)
  rw [Array.foldl_toList, Array.foldl_toList] at le
  exact Nat.add_le_add_right le _

/-- Composition under the dictionary's total-symbol guard. Work counts the
calls, their source charges, the range pushes and the final lookups and
reference writes. Storage counts both arrays, excluding source state. -/
theorem exports_limits (L : Limits) (p : Params) (src : Source σ) {charge : σ → Nat} {cap : Nat}
    (hc : ∀ s, charge s ≤ cap) (st : Loop) (s : σ) (ht : p.total ≤ L.maxSymbolsTotal) :
    let t := meteredExports p src charge st s
    t.calls + t.cost + t.indices + t.lookups + t.selected ≤
      exportRunLimit L.maxSymbolsTotal * (1 + cap) + 3 * L.maxSymbolsTotal ∧
    t.indices + t.selected ≤ 2 * L.maxSymbolsTotal := by
  obtain ⟨calls,cost,pushes,reads,slots,_⟩ := exports_bound p src hc st s
  have le : (meteredExports p src charge st s).calls ≤ exportRunLimit L.maxSymbolsTotal := by
    unfold exportRunLimit at *
    omega
  have h := Nat.mul_le_mul_right cap le
  dsimp only
  rw [Nat.mul_add, Nat.mul_one]
  constructor <;> omega

end JBIG2.Resources
