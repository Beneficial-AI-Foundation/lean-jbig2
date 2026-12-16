import JBIG2Spec.Resources.DictStep
import JBIG2Spec.Resources.TextSources
import JBIG2Spec.Resources.Export

/-!
# Arithmetic dictionary source costs (Plan §4 S3, T.88 6.5.5, 6.5.8–10 and Annex A)

The direct path exchanges the integer and refinement context array for the
generic array during a single decode. Track both sizes independently through
that swap, nested text, single refinements and exports. Integer work counts
MQ decisions. Bitmap work counts validation and row and pixel iterations
as in the arithmetic text meter. Failed validation requests no bitmap.
-/

namespace JBIG2.Resources
open SymbolDict
open MQ (Dec)

/-- Context sizes at entry, allowing both fresh and retained contexts. -/
def ArithDictRetained (size gb : Nat) (s : ArithState) : Prop :=
  s.d.cx.size = size ∧ s.gb.size = gb

/-- Validation precedes allocation and decoding of a direct symbol. -/
def arithDictDirect (gp : Generic.Params) : Nat × Nat :=
  match Generic.validate gp with
  | none => (1, 0)
  | some _ => (1 + bitmapTicks gp.width gp.height, packed gp.width gp.height)

/-- The charge tracks the actual path on the swapped decoder. Each tick
admits at most one MQ decision. -/
theorem arithDictDirect_trace (gp : Generic.Params) (d : Dec) :
    match Generic.decode gp d with
    | none => arithDictDirect gp = (1, 0) ∧ Generic.validate gp = none
    | some out => arithDictDirect gp =
        (1 + bitmapTicks gp.width gp.height, out.1.data.size) ∧
        PackedRun (Bitmap.alloc gp.width gp.height false) d (bitmapTicks gp.width gp.height) out := by
  cases h : Generic.decode gp d with
  | none =>
    have bad := (generic_invalid gp d).mp h
    exact ⟨by rw [arithDictDirect, bad], bad⟩
  | some out =>
    obtain ⟨run, _, _, valid, _⟩ := generic_run h
    refine ⟨?_, run⟩
    rw [arithDictDirect, valid, run.storage.1, (Bitmap.alloc _ _ _).size_eq]
    rfl

/-- One refinement, using the same cost model as a text instance. -/
def arithDictRefine (rp : Refine.Params) : Nat × Nat :=
  (textRefineWork rp, if (Refine.validate rp).isSome then packed rp.width rp.height else 0)

/-- A rejected template incurs only the validation charge. Successful
refinement charges exactly the output storage. -/
theorem arithDictRefine_trace (rp : Refine.Params) (d : Dec) :
    match Refine.decode rp d with
    | none => arithDictRefine rp = (1, 0) ∧ Refine.validate rp = none
    | some out => arithDictRefine rp =
        (1 + bitmapTicks rp.width rp.height, out.1.data.size) ∧
        PackedRun (Bitmap.alloc rp.width rp.height false) d (bitmapTicks rp.width rp.height) out := by
  cases h : Refine.decode rp d with
  | none =>
    have bad := (refine_invalid rp d).mp h
    exact ⟨by rw [arithDictRefine, textRefineWork, bad]; rfl, bad⟩
  | some out =>
    obtain ⟨_, _, valid, _, run, _⟩ := refine_metered h
    refine ⟨?_, run⟩
    rw [arithDictRefine, textRefineWork, valid, run.storage.1, (Bitmap.alloc _ _ _).size_eq]
    rfl

/-- IAID always consumes the dictionary code length. Aggregation uses the
actual incoming decoder and the base chosen by Text.decodeE. -/
def arithDictCharges (p : Params) : DictCharges ArithState where
  int t s := iaxReads s.d (refineContextCount p + t.offset)
  symbolId _ := p.codeLen
  direct w h _ := arithDictDirect (genericParams p w h)
  refine rp _ := arithDictRefine rp
  aggregate tp s :=
    let base := Text.refineContextCount tp
    let m := meterTextLoop tp (Text.arithSource base tp.symCodeLen)
      (arithTextCharges base tp.symCodeLen) s.d
    (m.work, m.bytes)

/-- Maximum charges per call after the dictionary code-length guard. -/
def arithDictCap (L : Limits) : DictCap :=
  let bitmap := 1 + (L.maxPageArea + L.maxPageSide)
  ⟨38, 63, bitmap, bitmap, textRegionWork L (arithTextCap L)⟩

/-- The charged integer decisions lead to the actual next state, including
an OOB outcome. Only the main context array is used. -/
theorem arithDict_int_trace (p : Params) (t : IntDecode.IAxKind) (s : ArithState) :
    let n := (arithDictCharges p).int t s
    n ≤ 38 ∧ ∃ v u k, (arithSource p).int t s = .ok (v,u) ∧ u.gb = s.gb ∧
      Decisions s.d n k u.d ∧ k ≤ 608 := by
  obtain ⟨le, k, tr, shifts⟩ := iaxReads_trace s.d (refineContextCount p + t.offset)
  generalize h : IntDecode.decodeIAx s.d (refineContextCount p + t.offset) = r at tr
  obtain ⟨v,d⟩ := r
  exact ⟨le, v, {s with d}, k, by simp only [arithSource, h], rfl, tr, shifts⟩

/-- The dictionary ID read charges exactly its code length, even for zero bits. -/
theorem arithDict_id_trace (p : Params) (s : ArithState) :
    ∃ v u k, (arithSource p).symbolId s = .ok (v,u) ∧ u.gb = s.gb ∧
      Decisions s.d ((arithDictCharges p).symbolId s) k u.d := by
  obtain ⟨k, tr⟩ := decodeIAID_trace s.d (refineContextCount p + IntDecode.iaidOffset) p.codeLen
  generalize h : IntDecode.decodeIAID s.d (refineContextCount p + IntDecode.iaidOffset)
    p.codeLen = r at tr
  obtain ⟨v,d⟩ := r
  exact ⟨v, {s with d}, k, by simp only [arithSource, h], rfl, tr⟩

/-- Arithmetic source contract for arbitrary incoming MQ state and context
sizes. All work and byte bounds include failed calls. -/
theorem arithDict_contract (L : Limits) (p : Params) (size gb : Nat)
    (limits : p.limits = some L) (width : p.codeLen ≤ 63) :
    DictContract L p (arithSource p) (ArithDictRetained size gb)
      (arithDictCharges p) (arithDictCap L) where
  int t s hs := by
    obtain ⟨le, v, u, _, eq, kept, tr, _⟩ := arithDict_int_trace p t s
    refine ⟨le, ?_⟩
    rw [eq]
    rintro _ _ ok
    cases ok
    exact ⟨tr.bounds.1.trans hs.1, by rw [kept]; exact hs.2⟩
  symbolId s hs := by
    obtain ⟨v, u, _, eq, kept, tr⟩ := arithDict_id_trace p s
    refine ⟨width, ?_⟩
    rw [eq]
    rintro _ _ ok
    cases ok
    exact ⟨tr.bounds.1.trans hs.1, by rw [kept]; exact hs.2⟩
  direct w h s hs dims := by
    have d : Dims L (genericParams p w h).width (genericParams p w h).height := dims
    refine ⟨?_, ?_, ?_⟩
    · simp only [arithDictCharges, arithDictDirect, arithDictCap]
      split
      · exact Nat.le_add_right ..
      · exact Nat.add_le_add_left d.ticks.1 _
    · simp only [arithDictCharges, arithDictDirect]
      split
      · exact Nat.zero_le _
      · exact Nat.le_refl _
    · intro b u ok
      cases s
      simp only [arithSource] at ok
      split at ok
      · rename_i _ _ dec
        cases ok
        obtain ⟨hw, hh, _, _, _, cx, _⟩ := generic_fits d dec
        exact ⟨hw, hh, hs.1, cx.trans hs.2⟩
      · cases ok
  refine rp s hs dims := by
    refine ⟨textRefineWork_le dims, ?_, ?_⟩
    · simp only [arithDictCharges, arithDictRefine]
      split
      · exact Nat.le_refl _
      · exact Nat.zero_le _
    · intro b u ok
      simp only [arithSource] at ok
      split at ok
      · rename_i _ _ dec
        cases ok
        obtain ⟨hw, hh, _, _, _, cx, _⟩ := refine_fits dims dec
        exact ⟨hw, hh, cx.trans hs.1, hs.2⟩
      · cases ok
  aggregate w h n syms s hs dims count fit := by
    let tp := aggParams p w h n syms
    have inputs : TextInputs L tp := ⟨limits, fit⟩
    have contract := arithText_contract L (Text.refineContextCount tp) tp.symCodeLen size width
    obtain ⟨_, _, _, _, bytes, work, post⟩ := contract.decodeWith inputs hs.1 dims count
    refine ⟨work, bytes, ?_⟩
    intro b u ok
    simp only [arithSource] at ok
    split at ok
    · rename_i _ _ dec
      cases ok
      obtain ⟨hw, hh, _, _, cx⟩ := post _ _ dec
      exact ⟨hw, hh, cx, hs.2⟩
    · cases ok

/-- A successful dictionary guard supplies all source assumptions. -/
theorem arithDict_checked {L : Limits} {hd : SymbolDictHeader} {inputs : Array Bitmap}
    {off : Nat} (guard : checkDict L hd inputs.size off = .ok ()) (size gb : Nat) :
    let p := Params.ofHeader hd inputs (some L)
    DictContract L p (arithSource p) (ArithDictRetained size gb)
      (arithDictCharges p) (arithDictCap L) :=
  arithDict_contract L _ size gb rfl (checkDict_codeFits guard).1

/-- IAEX cost bound at any incoming state, including unsuccessful runs. -/
theorem arithDict_export_cap (p : Params) (s : ArithState) :
    (arithDictCharges p).int .iaex s ≤ 38 :=
  (arithDict_int_trace p .iaex s).1

/-- Export work and storage after the total-symbol guard. Each run pays
for the call and at most 38 decisions, including the zero-total run. -/
theorem arithDict_exports (L : Limits) (p : Params) (st : Loop) (s : ArithState)
    (total : p.total ≤ L.maxSymbolsTotal) :
    let t := meteredExports p (arithSource p) ((arithDictCharges p).int .iaex) st s
    t.calls + t.cost + t.indices + t.lookups + t.selected ≤
      Spec.SymbolDict.exportRunLimit L.maxSymbolsTotal * 39 + 3 * L.maxSymbolsTotal ∧
    t.indices + t.selected ≤ 2 * L.maxSymbolsTotal :=
  exports_limits L p _ (arithDict_export_cap p) st s total

end JBIG2.Resources
