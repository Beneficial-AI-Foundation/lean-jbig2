import JBIG2Spec.SymbolDictEquiv.Symbol
import JBIG2Spec.SymbolDictEquiv.Columns

/-!
# C9 for all dictionary modes over related sources (Plan.md §§4–5, T.88 6.5.5–6.5.10)

The list specification checks symbol dimensions and cumulative work before
each symbol, even in collective mode. It guards aggregate counts in the source
and collective area at class completion. Supply a source with the corresponding
nested text guards for finite limits. Removing limits recovers the original
specification. The fast symbol array always includes the input symbols and
earlier classes. In collective mode only the widths grow before class completion.
-/

namespace JBIG2.Spec.SymbolDictEquiv.Checked

open TextEquiv (ERel)
open JBIG2.Spec.SymbolDict

variable {σ τ : Type} {fs : JBIG2.SymbolDict.Source σ} {ss : SymbolDict.Source τ}
  {R : σ → τ → Prop} {p : JBIG2.SymbolDict.Params}

/-- The next symbol must fit the symbol, bitmap and cumulative work bounds. -/
def fits (limits : Option Limits) (work w h : Nat) : Bool :=
  match limits with
  | none => true
  | some L => decide ((w ≤ L.maxSymbolSide ∧ h ≤ L.maxSymbolSide ∧
      w ≤ L.maxPageSide ∧ h ≤ L.maxPageSide ∧ w * h ≤ L.maxPageArea) ∧
      work + w * h ≤ L.maxWork)

/-- The independent guard agrees with all fast checks at any offset. -/
theorem fits_iff (p : JBIG2.SymbolDict.Params) (work w h off : Nat) :
    fits p.limits work w h = true ↔ JBIG2.SymbolDict.checkAdd p work w h off = .ok () := by
  rw [checkAdd_ok_iff]
  cases hl : p.limits with
  | none => simp [fits, symOk_none hl, WorkOk, hl]
  | some L => simp [fits, symOk_some hl, checkBitmapSize_ok_iff, WorkOk, hl]

/-- Step 4c with a limit check before each width is recorded. -/
def classLoop (limits : Option Limits) (sp : Params) (src : Source τ) (h : Nat)
    (prior : List Bitmap) :
    Nat → Int → Nat → List Nat → List Bitmap → τ → Option (List Nat × List Bitmap × τ)
  | 0, _, _, ws, bs, s =>
    match src.int .iadw s with
    | some (none, s) => some (ws, bs, s)
    | _ => none
  | m + 1, symW, work, ws, bs, s =>
    match src.int .iadw s with
    | none => none
    | some (none, s) => some (ws, bs, s)
    | some (some dw, s) =>
      if symW + dw < 0 then none else
      let w := (symW + dw).toNat
      if fits limits work w h then
        match addSymbol sp (Symbol.checked limits src) h prior w ws bs s with
        | none => none
        | some (ws, bs, s) =>
          classLoop limits sp src h prior m (symW + dw) (work + w * h) ws bs s
      else none

/-- Step 4 with checked width classes and collective area, counting each
class's work once on entry to the next class. -/
def heightLoop (limits : Option Limits) (sp : Params) (src : Source τ) :
    Nat → Nat → Nat → Loop → τ → Option (Loop × τ)
  | 0, _, _, st, s => if sp.numNewSyms ≤ st.sizes.length then some (st, s) else none
  | fuel + 1, empties, work, st, s =>
    if sp.numNewSyms ≤ st.sizes.length then some (st, s) else
    match src.value .iadh s with
    | none => none
    | some (dh, s) =>
      match nextHeight st.hcHeight dh with
      | none => none
      | some h =>
        match classLoop limits sp src h (sp.inputSymbols ++ st.newSyms)
            (sp.numNewSyms - st.sizes.length) 0 work [] [] s with
        | none => none
        | some (ws, bs, s) =>
          match Columns.finishClassChecked limits sp src h ws bs s with
          | none => none
          | some (bms, s) =>
            let work := work + sizesWork (ws.map (·, h))
            match ws with
            | [] =>
              match empties with
              | 0 => none
              | e + 1 => heightLoop limits sp src fuel e work (st.addClass h ws bms) s
            | _ :: _ => heightLoop limits sp src fuel empties work (st.addClass h ws bms) s

/-- Checked 6.5.5 with the original export and selection procedures. -/
def decode (limits : Option Limits) (sp : Params) (src : Source τ) (s : τ) :
    Option (Result × τ) :=
  match heightLoop limits sp src (heightClassFuel sp.numNewSyms) (emptyClassLimit sp.numNewSyms) 0
    ⟨[], [], 0⟩ s with
  | none => none
  | some (st, s) =>
    match exportLoop src sp.total (exportRunLimit sp.total) 0 false [] s with
    | none => none
    | some (flags, s) => (finish sp st flags).map (·, s)

/-- Removing the guards recovers the original class procedure at any work count. -/
theorem classLoop_none (sp : Params) (src : Source τ) (h : Nat) (prior : List Bitmap)
    (m : Nat) (symW : Int) (work : Nat) (ws : List Nat) (bs : List Bitmap) (s : τ) :
    classLoop none sp src h prior m symW work ws bs s =
      SymbolDict.classLoop sp src h prior m symW ws bs s := by
  induction m generalizing symW work ws bs s with
  | zero => rfl
  | succ m ih =>
    rw [classLoop, SymbolDict.classLoop]
    simp only [fits, ↓reduceIte, Symbol.checked_none, ih]
    rfl

/-- Without limits the work accumulator is immaterial between classes. -/
theorem heightLoop_none (sp : Params) (src : Source τ) (fuel empties work : Nat)
    (st : Loop) (s : τ) :
    heightLoop none sp src fuel empties work st s = SymbolDict.heightLoop sp src fuel empties st s := by
  induction fuel generalizing empties work st s with
  | zero => rfl
  | succ fuel ih =>
    rw [heightLoop, SymbolDict.heightLoop]
    simp only [classLoop_none, Columns.finishClassChecked, Columns.collectiveFits,
      Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, ih]
    rfl

/-- The unlimited procedure is the original specification, for every source. -/
theorem decode_none (sp : Params) (src : Source τ) (s : τ) :
    decode none sp src s = SymbolDict.decode sp src s := by
  unfold decode SymbolDict.decode
  rw [heightLoop_none]
  rfl

private theorem step {α β : Type} {T : α → β → Prop} {x : Except Error α} {y : Option β}
    (h : ERel T x y) :
    (∃ e, x = .error e ∧ y = none) ∨ ∃ a b, x = .ok a ∧ y = some b ∧ T a b := by
  cases x with
  | error e =>
    cases y with
    | none => exact .inl ⟨e, rfl, rfl⟩
    | some => exact h.elim
  | ok a =>
    obtain ⟨b, he, ht⟩ := h.of_ok
    exact .inr ⟨a, b, rfl, he, ht⟩

/-- Widths agree. The fast array also contains earlier symbols, while the
spec class accumulates no bitmaps at all in collective mode. -/
def ClassRel (p : JBIG2.SymbolDict.Params) (prior : List Bitmap) (R : σ → τ → Prop)
    (x : Array Nat × Array JBIG2.Bitmap × σ) (y : List Nat × List Bitmap × τ) : Prop :=
  x.1.toList = y.1 ∧ x.2.1.toList.map JBIG2.Bitmap.toSpec = prior ++ y.2.1 ∧
    (p.collective = true → y.2.1 = []) ∧ R x.2.2 y.2.2

/-- One guarded addition, including the deferred bitmap in collective mode. -/
theorem addSymbol_sim (hs : Symbol.SourceSim p fs ss R) (h w work : Nat) (prior : List Bitmap)
    (ws : Array Nat) (syms : Array JBIG2.Bitmap) (bs : List Bitmap) {a : σ} {b : τ}
    (hsy : syms.toList.map JBIG2.Bitmap.toSpec = prior ++ bs)
    (hbs : p.collective = true → bs = []) (hr : R a b) :
    ERel (ClassRel p prior R) (JBIG2.SymbolDict.addSymbol p fs h w work ws syms a)
      (if fits p.limits work w h then
         addSymbol p.toSpec (Symbol.checked p.limits ss) h prior w ws.toList bs b
       else none) := by
  unfold JBIG2.SymbolDict.addSymbol addSymbol
  rw [show p.toSpec.collective = p.collective from rfl]
  cases he : JBIG2.SymbolDict.checkAdd p work w h (fs.offset a) with
  | error =>
    have bad : ¬ fits p.limits work w h = true := by
      rw [fits_iff p work w h (fs.offset a), he]
      simp
    rw [ite_eq_right bad]
    trivial
  | ok u =>
    cases u
    rw [ite_eq_left ((fits_iff _ _ _ _ _).mpr he)]
    cases hc : p.collective with
    | true => exact ⟨by simp, hsy, hbs, hr⟩
    | false =>
      have he := Symbol.symbolBitmap_sim hs w h syms hr
      rw [hsy] at he
      rcases step he with ⟨e, x, y⟩ | ⟨⟨bm, a'⟩, ⟨bm', b'⟩, x, y, hb, hr'⟩
      · rw [x, y]; trivial
      rw [x, y]
      change bm.toSpec = bm' at hb
      exact ⟨by simp, by simp [hsy, hb], by simp [hc], hr'⟩

/-- A whole width class, including a last OOB when no more symbols are allowed. -/
theorem classLoop_sim (hs : Symbol.SourceSim p fs ss R) (h : Nat) (prior : List Bitmap)
    (m : Nat) (symW : Int) (work : Nat) (ws : Array Nat) (syms : Array JBIG2.Bitmap)
    (bs : List Bitmap) {a : σ} {b : τ}
    (hsy : syms.toList.map JBIG2.Bitmap.toSpec = prior ++ bs)
    (hbs : p.collective = true → bs = []) (hr : R a b) :
    ERel (ClassRel p prior R) (JBIG2.SymbolDict.classLoop p fs h m symW work ws syms a)
      (classLoop p.limits p.toSpec ss h prior m symW work ws.toList bs b) := by
  induction m generalizing symW work ws syms bs a b with
  | zero =>
    rw [JBIG2.SymbolDict.classLoop, classLoop]
    rcases step (hs.int .iadw a b hr) with ⟨e, x, y⟩ | ⟨⟨v, a₁⟩, ⟨v', b₁⟩, x, y, hv, h₁⟩
    · rw [x, y]; trivial
    change v = v' at hv
    rw [x, y, ← hv]
    cases v with
    | none => exact ⟨rfl, hsy, hbs, h₁⟩
    | some => trivial
  | succ m ih =>
    rw [JBIG2.SymbolDict.classLoop, classLoop]
    rcases step (hs.int .iadw a b hr) with ⟨e, x, y⟩ | ⟨⟨v, a₁⟩, ⟨v', b₁⟩, x, y, hv, h₁⟩
    · rw [x, y]; trivial
    change v = v' at hv
    rw [x, y, ← hv]
    cases v with
    | none => exact ⟨rfl, hsy, hbs, h₁⟩
    | some dw =>
      by_cases hn : symW + dw < 0
      · simp only [hn, ↓reduceIte, ERel]
      simp only [hn, ↓reduceIte]
      have he := addSymbol_sim hs h (symW + dw).toNat work prior ws syms bs hsy hbs h₁
      cases hf : fits p.limits work (symW + dw).toNat h <;>
        simp only [hf, Bool.false_eq_true, ↓reduceIte] at he ⊢
      · rcases step he with ⟨e, x, _⟩ | ⟨_, _, _, he, _⟩
        · rw [x]; trivial
        · contradiction
      rcases step he with ⟨e, x, y⟩ | ⟨⟨ws', syms', a₂⟩, ⟨l, bs', b₂⟩, x, y, hw, hy, hb, h₂⟩
      · rw [x, y]; trivial
      change ws'.toList = l at hw
      rw [x, y, ← hw]
      exact ih _ _ ws' syms' bs' hy hb h₂

/-- Step 4 for arbitrary sources, including empty classes and collective reads. -/
theorem heightLoop_sim (hs : Symbol.SourceSim p fs ss R)
    (hc : p.collective = true → Columns.CollectiveSim p.limits fs ss R)
    (fuel empties work : Nat) (st : JBIG2.SymbolDict.Loop) (sst : Loop)
    {a : σ} {b : τ} (hst : LoopRel p st sst) (hr : R a b) :
    ERel (fun x y => LoopRel p x.1 y.1 ∧ R x.2 y.2)
      (JBIG2.SymbolDict.heightLoop p fs fuel empties work st a)
      (heightLoop p.limits p.toSpec ss fuel empties work sst b) := by
  have hn : p.toSpec.numNewSyms = p.numNewSyms := rfl
  induction fuel generalizing empties work st sst a b with
  | zero =>
    rw [JBIG2.SymbolDict.heightLoop, heightLoop, hn, ← hst.2.1, Array.length_toList]
    split
    · exact ⟨hst, hr⟩
    · trivial
  | succ fuel ih =>
    obtain ⟨syms, sizes, hc0⟩ := st
    obtain ⟨newSyms, ssizes, shc⟩ := sst
    obtain ⟨hsy, hsz, hhc⟩ := hst
    simp only at hsy hsz hhc
    subst hsz hhc
    rw [JBIG2.SymbolDict.heightLoop, heightLoop]
    simp only [hn, Array.length_toList]
    by_cases hd : p.numNewSyms ≤ sizes.size
    · simp only [hd, ↓reduceIte]
      exact ⟨⟨hsy, rfl, rfl⟩, hr⟩
    simp only [hd, ↓reduceIte]
    rcases step (value_sim hs.toSourceSim .iadh hr) with
      ⟨e, x, y⟩ | ⟨⟨dh, a₁⟩, ⟨dh', b₁⟩, x, y, he, h₁⟩
    · rw [x, y]; trivial
    change dh = dh' at he
    simp only [x, y, ← he]
    cases nextHeight hc0 dh with
    | none => trivial
    | some h =>
      simp only
      have hw := classLoop_sim hs h (p.toSpec.inputSymbols ++ newSyms)
        (p.numNewSyms - sizes.size) 0 work #[] syms [] (by rw [hsy, List.append_nil])
        (fun _ => rfl) h₁
      rw [Array.toList_empty] at hw
      rcases step hw with ⟨e, x, y⟩ |
        ⟨⟨ws, syms₁, a₂⟩, ⟨l, bs, b₂⟩, x, y, hw, hy, hb, h₂⟩
      · rw [x, y]; trivial
      change ws.toList = l at hw
      simp only [x, y, ← hw]
      have hf := Columns.finishClass_sim (p := p) hc h ws syms₁
        (p.toSpec.inputSymbols ++ newSyms) bs hy hb h₂
      rcases step hf with ⟨e, x, y⟩ | ⟨⟨syms₂, a₃⟩, ⟨bms, b₃⟩, x, y, hy', h₃⟩
      · rw [x, y]; trivial
      simp only [x, y, classWork_eq]
      have hr' := loopRel_addClass (p := p) (syms := syms₂) (newSyms := newSyms)
        (bs := bms) (sizes := sizes) (hc0 := hc0) (hc1 := hc0) (hh := h) (ws := ws) hy'
      have recur := fun e => ih e (work + sizesWork (ws.toList.map (·, h))) _ _
        (a := a₃) (b := b₃) hr' h₃
      cases hl : ws.toList with
      | nil =>
        have hz : ws.size = 0 := by rw [← Array.length_toList, hl]; rfl
        rw [ite_eq_left hz]
        cases empties with
        | zero => trivial
        | succ e => simpa only [hl] using recur e
      | cons w rest =>
        have hz : ws.size ≠ 0 := by rw [← Array.length_toList, hl]; simp
        rw [ite_eq_right hz]
        simpa only [hl] using recur empties

/-- C9 for all dictionary modes under the source hypotheses. All new symbols,
sizes, exported symbols and the final source state agree, or both sides fail. -/
theorem decode_sim (hs : Symbol.SourceSim p fs ss R)
    (hc : p.collective = true → Columns.CollectiveSim p.limits fs ss R)
    {a : σ} {b : τ} (hr : R a b) :
    ERel (fun x y => x.1.toSpec = y.1 ∧ R x.2 y.2)
      (JBIG2.SymbolDict.decode p fs a) (decode p.limits p.toSpec ss b) := by
  unfold JBIG2.SymbolDict.decode decode
  rw [show p.toSpec.numNewSyms = p.numNewSyms from rfl, JBIG2.SymbolDict.Params.total_toSpec]
  have hh := heightLoop_sim hs hc (heightClassFuel p.numNewSyms) (emptyClassLimit p.numNewSyms) 0
    ⟨p.inputSymbols, #[], 0⟩ ⟨[], [], 0⟩ ⟨by simp [JBIG2.SymbolDict.Params.toSpec], rfl, rfl⟩ hr
  rcases step hh with ⟨e, x, y⟩ | ⟨⟨st, a₁⟩, ⟨sst, b₁⟩, x, y, hst, h₁⟩
  · rw [x, y]; trivial
  simp only [x, y]
  have he := exportLoop_sim hs.toSourceSim p.total (exportRunLimit p.total) 0 false #[] [] rfl rfl h₁
  rcases step he with ⟨e, x, y⟩ | ⟨⟨idx, a₂⟩, ⟨flags, b₂⟩, x, y, hidx, h₂⟩
  · rw [x, y]; trivial
  simp only [x, y]
  have hf := finish_sim (st := st) (sst := sst) (idx := idx) (flags := flags)
    p (fs.offset a₂) hst hidx
  rcases step hf with ⟨e, x, y⟩ | ⟨u, v, x, y, huv⟩
  · rw [x, y]; trivial
  rw [x, y]
  exact ⟨huv, h₂⟩

/-- The same simulation against the original, unrestricted specification. -/
theorem decode_noLimits (hs : Symbol.SourceSim p fs ss R)
    (hc : p.collective = true → Columns.CollectiveSim p.limits fs ss R)
    (hl : p.limits = none) {a : σ} {b : τ} (hr : R a b) :
    ERel (fun x y => x.1.toSpec = y.1 ∧ R x.2 y.2)
      (JBIG2.SymbolDict.decode p fs a) (SymbolDict.decode p.toSpec ss b) := by
  simpa only [hl, decode_none] using decode_sim hs hc hr

end JBIG2.Spec.SymbolDictEquiv.Checked
