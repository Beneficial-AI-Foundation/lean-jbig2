import JBIG2Spec.Diagnostic.Rel
import JBIG2Spec.SymbolDictEquiv.Loop

/-!
# Dictionary symbols with diagnostics (Plan.md §§4–5, T.88 6.5.5 steps 4c–d, 6.5.8–9)

The reference procedure records widths and bitmaps in lists. A class has
access to earlier symbols for refinement, but returns only the new symbols.
A collective class records widths first and reads one bitmap at completion.
The source supplies error offsets at each step, including after failed
reference lookups and after a width beyond the allowed count.
-/

namespace JBIG2.Spec.Diagnostic.Dict

open IntDecode (IAxKind)
open SymbolDictEquiv.Checked (ClassRel)
open SymbolDictEquiv.Columns (splitColumns_all sumWidths_eq)

/-- Dictionary procedures with diagnostic errors and list-based bitmaps.
The aggregate decoder uses the dictionary limits for nested text refinement. -/
structure Source (τ : Type) where
  /-- A dictionary integer or an out-of-band marker. -/
  int : IAxKind → τ → Except Error (Option Int × τ)
  /-- The reference ID in a single refinement. -/
  symbolId : τ → Except Error (Nat × τ)
  /-- A direct generic region of the requested dimensions. -/
  direct : Nat → Nat → τ → Except Error (Bitmap × τ)
  /-- Table 18 refinement of a reference symbol. -/
  refine : Refine.Params → τ → Except Error (Bitmap × τ)
  /-- A Table 17 text region over the available symbols. -/
  aggregate : Spec.Text.Params → τ → Except Error (Bitmap × τ)
  /-- Read the collective bitmap for a whole height class. -/
  collective : Nat → Nat → τ → Except Error (Bitmap × τ)
  /-- The byte offset of the next field. -/
  offset : τ → Nat

variable {σ τ : Type}

/-- An out-of-band integer in a required field is reported at its starting offset. -/
def Source.value (src : Source τ) (t : IAxKind) (s : τ) : Except Error (Int × τ) :=
  match src.int t s with
  | .error e => .error e
  | .ok (none, _) => .error (Error.malformed .symbolDict (src.offset s) t.index 1)
  | .ok (some v, s') => .ok (v, s')

/-- Check symbol dimensions and accumulated work in diagnostic order. -/
def checkAdd (limits : Option Limits) (work w h off : Nat) : Except Error Unit :=
  match limits with
  | none => .ok ()
  | some L => do
    L.check .symbolSide w .symbolDict off
    L.check .symbolSide h .symbolDict off
    checkBitmapSize L w h .symbolDict off
    L.check .work (work + w * h) .symbolDict off

/-- Table 17's instance count is limited only when decoding an aggregate. -/
def checkInstances (limits : Option Limits) (n off : Nat) : Except Error Unit :=
  match limits with
  | none => .ok ()
  | some L => L.check .textInstances n .symbolDict off

/-- The collective buffer may be wider than a page. Its area is bounded. -/
def checkCollective (limits : Option Limits) (w h off : Nat) : Except Error Unit :=
  match limits with
  | none => .ok ()
  | some L => L.check .pageArea (w * h) .symbolDict off

/-- Table 18 reads both offsets before looking up the symbol ID. -/
def refineOne (p : SymbolDict.Params) (src : Source τ) (w h : Nat)
    (syms : List Bitmap) (s : τ) : Except Error (Bitmap × τ) := do
  let (id, s) ← src.symbolId s
  let (dx, s) ← src.value .iardx s
  let (dy, s) ← src.value .iardy s
  match syms[id]? with
  | none => throw (Error.malformed .symbolDict (src.offset s) id 2)
  | some ref => src.refine (SymbolDict.refineParams p w h ref dx dy) s

/-- 6.5.8, including single-instance refinement and aggregation. -/
def symbolBitmap (limits : Option Limits) (p : SymbolDict.Params) (src : Source τ)
    (w h : Nat) (syms : List Bitmap) (s : τ) : Except Error (Bitmap × τ) := do
  if p.refAgg then
    let (n, s) ← src.value .iaai s
    if n ≤ 0 then throw (Error.malformed .symbolDict (src.offset s) 0 3)
    else if n = 1 then refineOne p src w h syms s
    else
      checkInstances limits n.toNat (src.offset s)
      src.aggregate (SymbolDict.aggParams p w h n.toNat syms) s
  else src.direct w h s

/-- Record one width and decode the symbol immediately unless collective. -/
def addSymbol (limits : Option Limits) (p : SymbolDict.Params) (src : Source τ)
    (h : Nat) (prior : List Bitmap) (w work : Nat) (ws : List Nat) (bs : List Bitmap)
    (s : τ) : Except Error (List Nat × List Bitmap × τ) := do
  checkAdd limits work w h (src.offset s)
  if p.collective then pure (ws ++ [w], bs, s)
  else
    let (bm, s) ← symbolBitmap limits p src w h (prior ++ bs) s
    pure (ws ++ [w], bs ++ [bm], s)

/-- Width deltas through the terminating OOB. At zero remaining symbols,
the next delta must be OOB, including in a collective class. -/
def classLoop (limits : Option Limits) (p : SymbolDict.Params) (src : Source τ)
    (h : Nat) (prior : List Bitmap) :
    Nat → Int → Nat → List Nat → List Bitmap → τ → Except Error (List Nat × List Bitmap × τ)
  | 0, _, _, ws, bs, s => do
    let (v, s) ← src.int .iadw s
    match v with
    | none => pure (ws, bs, s)
    | some _ => throw (Error.malformed .symbolDict (src.offset s) 0 4)
  | m + 1, symW, work, ws, bs, s => do
    let (v, s) ← src.int .iadw s
    match v with
    | none => pure (ws, bs, s)
    | some dw =>
      let next := symW + dw
      if next < 0 then throw (Error.malformed .symbolDict (src.offset s) 0 5)
      let (ws, bs, s) ← addSymbol limits p src h prior next.toNat work ws bs s
      classLoop limits p src h prior m next (work + next.toNat * h) ws bs s

/-- Step 4d returns the decoded symbols, splitting a collective bitmap if required. -/
def finishClass (limits : Option Limits) (p : SymbolDict.Params) (src : Source τ)
    (h : Nat) (ws : List Nat) (bs : List Bitmap) (s : τ) : Except Error (List Bitmap × τ) := do
  if p.collective then
    checkCollective limits ws.sum h (src.offset s)
    let (bm, s) ← src.collective ws.sum h s
    pure (SymbolDict.splitColumns bm 0 ws, s)
  else pure (bs, s)

/-- The integer calls used outside nested text regions. -/
def uses (p : JBIG2.SymbolDict.Params) : IAxKind → Prop
  | .iadh | .iadw | .iaex => True
  | .iaai | .iardx | .iardy => p.refAgg = true
  | _ => False

/-- Source obligations for the selected dictionary mode, template and limits.
Collective decoding must supply enough columns for all the cuts. -/
structure SourceSim (p : JBIG2.SymbolDict.Params) (fs : JBIG2.SymbolDict.Source σ)
    (ss : Source τ) (R : σ → τ → Prop) : Prop where
  offset : ∀ {a b}, R a b → fs.offset a = ss.offset b
  int : ∀ t, uses p t → ∀ a b, R a b →
    Rel (fun x y => x.1 = y.1 ∧ R x.2 y.2) (fs.int t a) (ss.int t b)
  symbolId : p.refAgg = true → ∀ a b, R a b →
    Rel (fun x y => x.1 = y.1 ∧ R x.2 y.2) (fs.symbolId a) (ss.symbolId b)
  direct : p.refAgg = false → p.collective = false → ∀ w h a b, R a b →
    Rel (fun x y => x.1.toSpec = y.1 ∧ R x.2 y.2) (fs.direct w h a) (ss.direct w h b)
  refine : p.refAgg = true → ∀ w h ref dx dy a b, R a b →
    Rel (fun x y => x.1.toSpec = y.1 ∧ R x.2 y.2)
      (fs.refine (JBIG2.SymbolDict.refineParams p w h ref dx dy) a)
      (ss.refine (JBIG2.SymbolDict.refineParams p w h ref dx dy).toSpec b)
  aggregate : p.refAgg = true → ∀ w h n syms a b, 1 < n →
    SymbolDictEquiv.Symbol.instancesFit p.limits n = true → R a b →
    Rel (fun x y => x.1.toSpec = y.1 ∧ R x.2 y.2)
      (fs.aggregate (JBIG2.SymbolDict.aggParams p w h n syms) a)
      (ss.aggregate (JBIG2.SymbolDict.aggParams p w h n syms).toSpec b)
  collective : p.collective = true → ∀ w h a b,
    SymbolDictEquiv.Columns.collectiveFits p.limits w h = true → R a b →
    Rel (fun x y => x.1.toSpec = y.1 ∧ w ≤ x.1.width ∧ R x.2 y.2)
      (fs.collective w h a) (ss.collective w h b)

variable {p : JBIG2.SymbolDict.Params} {fs : JBIG2.SymbolDict.Source σ} {ss : Source τ}
  {R : σ → τ → Prop} {a : σ} {b : τ}

/-- Eliminate a related call into a shared error or two related results. -/
theorem step {α β : Type} {T : α → β → Prop} {x : Except Error α} {y : Except Error β}
    (h : Rel T x y) :
    (∃ e, x = .error e ∧ y = .error e) ∨ ∃ a b, x = .ok a ∧ y = .ok b ∧ T a b := by
  rcases x with e | v <;> rcases y with f | w
  · exact .inl ⟨e, rfl, congrArg Except.error (Eq.symm h)⟩
  · exact h.elim
  · exact h.elim
  · exact .inr ⟨v, w, rfl, rfl, h⟩

/-- A shared value and related next states, or the same error. -/
theorem read_step {α : Type} {x : Except Error (α × σ)} {y : Except Error (α × τ)}
    (h : Rel (fun u v => u.1 = v.1 ∧ R u.2 v.2) x y) :
    (∃ e, x = .error e ∧ y = .error e) ∨
      ∃ v a b, x = .ok (v, a) ∧ y = .ok (v, b) ∧ R a b := by
  rcases step h with he | ⟨⟨v, a⟩, ⟨w, b⟩, hx, hy, hv, hr⟩
  · exact .inl he
  · exact .inr ⟨v, a, b, hx, by rw [show v = w from hv, hy], hr⟩

/-- Required integers include a check for OOB at the original offset. -/
theorem value_sim (hs : SourceSim p fs ss R) (t : IAxKind) (ht : uses p t) (hr : R a b) :
    Rel (fun x y => x.1 = y.1 ∧ R x.2 y.2) (fs.value t a) (ss.value t b) := by
  unfold JBIG2.SymbolDict.Source.value Source.value
  rcases read_step (hs.int t ht a b hr) with ⟨e, x, y⟩ | ⟨v, a', b', x, y, hr'⟩
  · rw [x, y]; rfl
  rw [x, y, hs.offset hr]
  cases v with
  | none => rfl
  | some => exact ⟨rfl, hr'⟩

/-- Exact Table 18 simulation for every reference, including a missing symbol. -/
theorem refineOne_sim (hs : SourceSim p fs ss R) (hr : p.refAgg = true) (w h : Nat)
    (syms : Array JBIG2.Bitmap) (hab : R a b) :
    Rel (fun x y => x.1.toSpec = y.1 ∧ R x.2 y.2)
      (JBIG2.SymbolDict.refineOne p fs w h syms a)
      (refineOne p.toSpec ss w h (syms.toList.map JBIG2.Bitmap.toSpec) b) := by
  unfold JBIG2.SymbolDict.refineOne refineOne
  rcases read_step (hs.symbolId hr a b hab) with ⟨e, x, y⟩ | ⟨id, a₁, b₁, x, y, h₁⟩
  · rw [x, y]; rfl
  simp only [x, y, bind, Except.bind]
  rcases read_step (value_sim hs .iardx hr h₁) with ⟨e, x, y⟩ | ⟨dx, a₂, b₂, x, y, h₂⟩
  · rw [x, y]; rfl
  simp only [x, y]
  rcases read_step (value_sim hs .iardy hr h₂) with ⟨e, x, y⟩ | ⟨dy, a₃, b₃, x, y, h₃⟩
  · rw [x, y]; rfl
  simp only [x, y, List.getElem?_map, Array.getElem?_toList, hs.offset h₃]
  cases syms[id]? with
  | none => rfl
  | some ref => exact hs.refine hr w h ref dx dy a₃ b₃ h₃

/-- Exact 6.5.8 simulation outside collective mode. -/
theorem symbolBitmap_sim (hs : SourceSim p fs ss R) (hc : p.collective = false)
    (w h : Nat) (syms : Array JBIG2.Bitmap) (hab : R a b) :
    Rel (fun x y => x.1.toSpec = y.1 ∧ R x.2 y.2)
      (JBIG2.SymbolDict.symbolBitmap p fs w h syms a)
      (symbolBitmap p.limits p.toSpec ss w h (syms.toList.map JBIG2.Bitmap.toSpec) b) := by
  unfold JBIG2.SymbolDict.symbolBitmap symbolBitmap
  rw [show p.toSpec.refAgg = p.refAgg from rfl]
  cases hr : p.refAgg with
  | false => exact hs.direct hr hc w h a b hab
  | true =>
    rcases read_step (value_sim hs .iaai hr hab) with ⟨e, x, y⟩ | ⟨n, a', b', x, y, h'⟩
    · rw [x, y]; rfl
    simp only [x, y, bind, Except.bind, ↓reduceIte, hs.offset h']
    by_cases hn : n ≤ 0
    · rw [ite_eq_left hn, ite_eq_left hn]; rfl
    by_cases ho : n = 1
    · simp only [ho, ↓reduceIte]
      exact refineOne_sim hs hr w h syms h'
    simp only [hn, ho, ↓reduceIte, ← SymbolDictEquiv.Symbol.aggParams_toSpec]
    rw [show checkInstances p.limits n.toNat (ss.offset b') =
      JBIG2.SymbolDict.checkInstances p n.toNat (ss.offset b') from rfl]
    cases he : JBIG2.SymbolDict.checkInstances p n.toNat (ss.offset b') with
    | error => rfl
    | ok u =>
      cases u
      exact hs.aggregate hr w h n.toNat syms a' b' (by omega)
        ((SymbolDictEquiv.Symbol.checkInstances_ok_iff _ _ _).mp he) h'

private theorem checkAdd_eq (p : JBIG2.SymbolDict.Params) (work w h off : Nat) :
    JBIG2.SymbolDict.checkAdd p work w h off = checkAdd p.limits work w h off := by
  unfold JBIG2.SymbolDict.checkAdd JBIG2.SymbolDict.checkSymbol JBIG2.SymbolDict.checkWork checkAdd
  cases p.limits with
  | none => rfl
  | some L =>
    simp only [bind, Except.bind]
    cases L.check .symbolSide w .symbolDict off <;>
      cases L.check .symbolSide h .symbolDict off <;> rfl

/-- Width recording, symbol and work guards, and optional bitmap decoding. -/
theorem addSymbol_sim (hs : SourceSim p fs ss R) (h w work : Nat) (prior : List Bitmap)
    (ws : Array Nat) (syms : Array JBIG2.Bitmap) (bs : List Bitmap)
    (hsy : syms.toList.map JBIG2.Bitmap.toSpec = prior ++ bs)
    (hbs : p.collective = true → bs = []) (hr : R a b) :
    Rel (ClassRel p prior R) (JBIG2.SymbolDict.addSymbol p fs h w work ws syms a)
      (addSymbol p.limits p.toSpec ss h prior w work ws.toList bs b) := by
  unfold JBIG2.SymbolDict.addSymbol addSymbol
  rw [checkAdd_eq, hs.offset hr, show p.toSpec.collective = p.collective from rfl]
  cases checkAdd p.limits work w h (ss.offset b) with
  | error => rfl
  | ok u =>
    cases u
    cases hc : p.collective with
    | true => exact ⟨by simp, hsy, hbs, hr⟩
    | false =>
      have he := symbolBitmap_sim hs hc w h syms hr
      rw [hsy] at he
      rcases step he with ⟨e, x, y⟩ | ⟨⟨bm, a'⟩, ⟨bm', b'⟩, x, y, hb, hr'⟩
      · rw [x, y]; rfl
      rw [x, y]
      change bm.toSpec = bm' at hb
      exact ⟨by simp, by simp [hsy, hb], by simp [hc], hr'⟩

/-- A complete width class, with the exact error for an unexpected delta
beyond the declared count or a negative symbol width. -/
theorem classLoop_sim (hs : SourceSim p fs ss R) (h : Nat) (prior : List Bitmap)
    (m : Nat) (symW : Int) (work : Nat) (ws : Array Nat) (syms : Array JBIG2.Bitmap)
    (bs : List Bitmap) (hsy : syms.toList.map JBIG2.Bitmap.toSpec = prior ++ bs)
    (hbs : p.collective = true → bs = []) (hr : R a b) :
    Rel (ClassRel p prior R) (JBIG2.SymbolDict.classLoop p fs h m symW work ws syms a)
      (classLoop p.limits p.toSpec ss h prior m symW work ws.toList bs b) := by
  induction m generalizing symW work ws syms bs a b with
  | zero =>
    rw [JBIG2.SymbolDict.classLoop, classLoop]
    rcases read_step (hs.int .iadw trivial a b hr) with ⟨e, x, y⟩ | ⟨v, a₁, b₁, x, y, h₁⟩
    · rw [x, y]; rfl
    rw [x, y]
    cases v with
    | none => exact ⟨rfl, hsy, hbs, h₁⟩
    | some => simp only [bind, Except.bind, hs.offset h₁]; rfl
  | succ m ih =>
    rw [JBIG2.SymbolDict.classLoop, classLoop]
    rcases read_step (hs.int .iadw trivial a b hr) with ⟨e, x, y⟩ | ⟨v, a₁, b₁, x, y, h₁⟩
    · rw [x, y]; rfl
    rw [x, y]
    cases v with
    | none => exact ⟨rfl, hsy, hbs, h₁⟩
    | some dw =>
      simp only [bind, Except.bind, hs.offset h₁]
      by_cases hn : symW + dw < 0
      · rw [ite_eq_left hn, ite_eq_left hn]; rfl
      simp only [hn, ↓reduceIte]
      have he := addSymbol_sim hs h (symW + dw).toNat work prior ws syms bs hsy hbs h₁
      rcases step he with ⟨e, x, y⟩ | ⟨⟨ws', syms', a₂⟩, ⟨l, bs', b₂⟩, x, y, hw, hy, hb, h₂⟩
      · rw [x, y]; rfl
      change ws'.toList = l at hw
      rw [x, y, ← hw]
      exact ih _ _ ws' syms' bs' hy hb h₂

/-- Class completion, including collective size and data failures and the
split into exactly the recorded widths. -/
theorem finishClass_sim (hs : SourceSim p fs ss R) (h : Nat) (ws : Array Nat)
    (syms : Array JBIG2.Bitmap) (prior bs : List Bitmap)
    (hsy : syms.toList.map JBIG2.Bitmap.toSpec = prior ++ bs)
    (hbs : p.collective = true → bs = []) (hr : R a b) :
    Rel (fun x y => x.1.toList.map JBIG2.Bitmap.toSpec = prior ++ y.1 ∧ R x.2 y.2)
      (JBIG2.SymbolDict.finishClass p fs h ws syms a)
      (finishClass p.limits p.toSpec ss h ws.toList bs b) := by
  unfold JBIG2.SymbolDict.finishClass finishClass
  rw [show p.toSpec.collective = p.collective from rfl]
  cases hc : p.collective with
  | false => exact ⟨hsy, hr⟩
  | true =>
    rw [hbs hc, List.append_nil] at hsy
    simp only [↓reduceIte, sumWidths_eq, hs.offset hr, bind, Except.bind]
    rw [show checkCollective p.limits ws.toList.sum h (ss.offset b) =
      JBIG2.SymbolDict.checkCollective p ws.toList.sum h (ss.offset b) from rfl]
    cases he : JBIG2.SymbolDict.checkCollective p ws.toList.sum h (ss.offset b) with
    | error => rfl
    | ok u =>
      cases u
      have he' := hs.collective hc _ _ a b
        ((SymbolDictEquiv.Columns.checkCollective_ok_iff _ _ _ _).mp he) hr
      rcases step he' with ⟨e, x, y⟩ | ⟨⟨bm, a'⟩, ⟨bm', b'⟩, x, y, hb, hw, h'⟩
      · rw [x, y]; rfl
      rw [x, y]
      change bm.toSpec = bm' at hb
      refine ⟨?_, h'⟩
      exact (splitColumns_all bm ws syms hw).trans (by rw [hsy, hb])

end JBIG2.Spec.Diagnostic.Dict
