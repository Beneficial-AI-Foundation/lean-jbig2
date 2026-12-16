import JBIG2Spec.Resources.DictStep
import JBIG2Spec.Resources.Export

/-!
# Source state after dictionary exports (Plan §4 S3, T.88 6.5.10)

Every accepted run obtains its new state through IAEX, even when the run
is empty. Selection and the final count comparison leave that state alone.
-/

namespace JBIG2.Resources
open SymbolDict
open Spec.SymbolDict (exportRunLimit)

variable {σ : Type} {L : Limits} {p : Params} {src : Source σ} {inv : σ → Prop}
  {c : DictCharges σ} {cap : DictCap} {s u : σ}

/-- The production export loop preserves its source invariant at every
successful return, for any incoming partial index array. -/
theorem DictContract.exportLoop_inv (hc : DictContract L p src inv c cap)
    (hs : inv s) {total fuel index : Nat} {cur : Bool} {idx out : Array Nat}
    (ok : exportLoop src total fuel index cur idx s = .ok (out,u)) : inv u := by
  induction fuel generalizing index cur idx s with
  | zero => simp [exportLoop] at ok
  | succ fuel ih =>
    rw [exportLoop] at ok
    split at ok
    · cases ok
    · rename_i run t h
      have ht := (hc.value .iaex hs).2 run t h
      split at ok
      · cases ok
      · dsimp only at ok
        split at ok
        · cases ok
          exact ht
        · exact ih ht ok

/-- Successful metered exports preserve the same invariant, independently
of the choice of source charge and the contents of the symbol array. -/
theorem DictContract.exports_inv (hc : DictContract L p src inv c cap)
    (hs : inv s) {charge : σ → Nat} {st : Loop} {r : Result}
    (ok : (meteredExports p src charge st s).result = .ok (r,u)) : inv u := by
  have eq : (meteredExportLoop src charge p.total (exportRunLimit p.total) 0 false #[] s).result =
      exportLoop src p.total (exportRunLimit p.total) 0 false #[] s := by
    generalize exportRunLimit p.total = fuel
    generalize (0 : Nat) = index, false = cur, (#[] : Array Nat) = idx
    clear ok hs
    induction fuel generalizing index cur idx s with
    | zero => rfl
    | succ fuel ih =>
      rw [meteredExportLoop, exportLoop]
      cases src.value .iaex s with
      | error => rfl
      | ok pair =>
        obtain ⟨run,t⟩ := pair
        dsimp only
        split
        · rfl
        · split
          · rfl
          · exact ih _ _ _
  simp only [meteredExports, eq] at ok
  split at ok
  · cases ok
  · rename_i idx v run
    have hv := hc.exportLoop_inv hs run
    cases hf : (meteredExportFinish p st idx (src.offset v)).1 <;>
      simp only [hf, Except.map] at ok <;> cases ok
    exact hv

end JBIG2.Resources
