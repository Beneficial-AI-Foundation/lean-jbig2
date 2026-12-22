import JBIG2.SymbolDict
import JBIG2Spec.TextEquiv
import JBIG2Spec.GenericEquiv

/-!
# C9 for symbol dictionaries: arithmetic, without refinement or aggregation

Plan.md §4 (C9), §5.2 "Symbol dictionaries and text regions"; T.88 (08/2018) 6.5 (the symbol
dictionary decoding procedure 6.5.5, height classes 6.5.6–6.5.7, direct-coded symbols 6.5.8.1,
exported symbols 6.5.10) with SDHUFF = 0 and SDREFAGG = 0. The fast decoder `JBIG2.SymbolDict`
(`JBIG2/SymbolDict.lean`) mirrors the specification `JBIG2.Spec.SymbolDict`
(`JBIG2Spec/SymbolDict.lean`) function by function; this module relates them one to one, on
the model of `JBIG2.Spec.TextEquiv` (task 5.7).

## Shape

1. **Over abstract back ends.** `SourceSim fs ss R`: integers agree and direct-coded symbols
   agree through `Bitmap.toSpec`, new states related, failures coincide (`TextEquiv.ERel`). The
   fast decoder can also refuse a symbol size by its limits (`checkSymbol`, a no-op when
   `limits = none`), which the specification does not have; the step lemmas therefore use
   `BRel bad R`, `ERel` plus "the fast side failed and the spec succeeded with a `bad`
   result", `bad` = some decoded size fails `SymOk`. Steps: `addSymbol_sim`, `classLoop_sim`
   (fast `ws`/`syms` arrays = spec `ws` and `prior ++ bs`), `heightLoop_sim` (`LoopRel`:
   SDINSYMS ++ SDNEWSYMS, sizes, HCHEIGHT; `loopRel_addClass`), `exportLoop_sim` (fast export
   indices = `flagIdx` of the spec's flags; `pushRange_toList`, `flagIdx_append`,
   `flagIdx_replicate`), `finish_sim` (`selectExported_flagIdx`, `newSymbols_toSpec`),
   `decode_sim`. A failure blamed on the limits is pushed to the final spec result with
   `spec_classLoop_prefix` / `spec_heightLoop_prefix` (the spec only appends sizes). Since task
   6.9 the fast side also checks the dictionary's work (`checkAdd` = `checkSymbol` then
   `checkWork` of Σ w · h so far, carried through the loops): `bad` is `¬ SizesOk p 0 sizes`
   (every size passes `SymOk` and every running sum `WorkOk`), closed under prefixes
   (`sizesOk_append`); `sizesOk_of` turns per-size limits plus `sizesWork sizes ≤ maxWork`
   into `SizesOk`, `classWork_eq` relates the per-class work.
2. **The arithmetic back end.** `ArithRel start len gr`: the `Dec` and the spec MQ state with
   the integer context lists by C3's `LayoutRel` (base 0, as the fast module doc says), the
   separate generic array and the spec's generic list by C2's `CxRel`, the spec refinement
   list equal to `gr`. Integers by `call_layout`. A direct symbol: `rel_swapIn` gives C2's
   whole-array `Rel` for `{ d with cx := gb }`, C6 (`c6_generic_fast_rel`) decodes, and
   `regs_swapOut` + `layoutRel_of` restore `LayoutRel` for `{ d' with cx := ints }` (the
   registers never see the context array; the integer array was not touched), while
   `Rel.cx` relates the new generic array (`arith_sim`).
3. **Headlines** (SDREFAGG = 0, SBSYMCODELEN ≤ 63): `c9_symbolDict_fast_brel` (any limits),
   `c9_symbolDict_fast_rel` / `_fast_eq` / `_error_iff` / `_complete` (no limits: exact
   agreement, errors included, rule 5), `c9_symbolDict_fast_some` (soundness, any limits),
   `c9_symbolDict_complete_limits` (spec success with sizes and Σ w · h within the limits ⇒
   fast success); segment level `c9_symbolDict_decodeRegion` (a successful `decodeRegion` returns
   `Spec.SymbolDict.decodeArithFresh` of the coded bytes `[r.pos, r.stop)`) and
   `c9_symbolDict_decodeRegion_complete` (SDHUFF = 0, `checkDict` passed, every decoded size
   within `maxSymbolSide` and `checkBitmapSize`, Σ w · h ≤ `maxWork` ⇒ `decodeRegion`
   succeeds with the spec's result). SDREFAGG = 1 (refinement/aggregate symbols) and SDHUFF = 1
   are task 8.2.
-/

namespace JBIG2.Spec.SymbolDictEquiv

open JBIG2.MQ (Dec)
open JBIG2.Spec.SymbolDict (emptyClassLimit heightClassFuel exportRunLimit)
open JBIG2.Spec.IntCodeEquiv (IntCxs IntCall specCall fastCall LayoutRel Regs call_layout
  layoutRel_init)
open JBIG2.Spec.MQEquiv (Rel CxRel Sim)
open JBIG2.Spec.TextEquiv (ERel)

@[simp] private theorem eRel_ok_some {α β : Type} (R : α → β → Prop) (a : α) (b : β) :
    ERel R (.ok a) (some b) = R a b := rfl
@[simp] private theorem eRel_error_none {α β : Type} (R : α → β → Prop) (e : Error) :
    ERel R (.error e : Except Error α) (none : Option β) = True := rfl
@[simp] private theorem eRel_ok_none {α β : Type} (R : α → β → Prop) (a : α) :
    ERel R (.ok a) (none : Option β) = False := rfl
@[simp] private theorem eRel_error_some {α β : Type} (R : α → β → Prop) (e : Error) (b : β) :
    ERel R (.error e : Except Error α) (some b) = False := rfl

/-- `BRel bad R x y`: as `ERel R`, except that the fast side may fail where the spec succeeds
with a `bad` result (a limit the fast decoder checks and the specification does not have). -/
def BRel {α β : Type} (bad : β → Prop) (R : α → β → Prop) : Except Error α → Option β → Prop
  | .ok a, some b => R a b
  | .error _, none => True
  | .error _, some b => bad b
  | .ok _, none => False

@[simp] private theorem bRel_ok_some {α β : Type} (bad : β → Prop) (R : α → β → Prop) (a : α)
    (b : β) : BRel bad R (.ok a) (some b) = R a b := rfl
@[simp] private theorem bRel_error_none {α β : Type} (bad : β → Prop) (R : α → β → Prop)
    (e : Error) : BRel bad R (.error e : Except Error α) (none : Option β) = True := rfl
@[simp] private theorem bRel_ok_none {α β : Type} (bad : β → Prop) (R : α → β → Prop) (a : α) :
    BRel bad R (.ok a) (none : Option β) = False := rfl
@[simp] private theorem bRel_error_some {α β : Type} (bad : β → Prop) (R : α → β → Prop)
    (e : Error) (b : β) : BRel bad R (.error e : Except Error α) (some b) = bad b := rfl

/-- With an impossible `bad`, `BRel` is `ERel`. -/
theorem BRel.toERel {α β : Type} {bad : β → Prop} {R : α → β → Prop} (hb : ∀ b, ¬ bad b) :
    ∀ {x : Except Error α} {y : Option β}, BRel bad R x y → ERel R x y
  | .ok _, some _, h => h
  | .error _, none, _ => trivial
  | .ok _, none, h => h.elim
  | .error _, some b, h => hb b h

/-! ## Swapping the context array -/

/-- The registers do not see the context array. -/
theorem regs_swap {start : Nat} {d : Dec} {s : Spec.MQ.State} (cx : ByteArray)
    (h : Regs start d s) : Regs start { d with cx := cx } s :=
  ⟨⟨h.sim.c, h.sim.a, h.sim.ct, h.sim.pos, h.sim.data⟩, h.aLo, h.aHi⟩

/-- Swapping in a context array related to a spec list gives C2's full relation. -/
theorem rel_swapIn {start : Nat} {d : Dec} {s : Spec.MQ.State} {gb : ByteArray}
    {gbs : Spec.MQ.Contexts} (h : Regs start d s) (hg : CxRel gb gbs) :
    Rel start { d with cx := gb } s gbs :=
  ⟨⟨h.sim.c, h.sim.a, h.sim.ct, h.sim.pos, h.sim.data⟩, hg, h.aLo, h.aHi⟩

/-- C2's full relation gives the register relation of any swapped-out decoder. -/
theorem regs_swapOut {start : Nat} {d : Dec} {s : Spec.MQ.State} {cxs : Spec.MQ.Contexts}
    (h : Rel start d s cxs) (cx : ByteArray) : Regs start { d with cx := cx } s :=
  ⟨⟨h.sim.c, h.sim.a, h.sim.ct, h.sim.pos, h.sim.data⟩, h.aLo, h.aHi⟩

/-- The layout relation needs only the registers and the integer contexts: a decoder with
related registers and the same context array keeps it. -/
theorem layoutRel_of {start len : Nat} {d d' : Dec} {s s' : Spec.MQ.State} {c : IntCxs}
    (hL : LayoutRel start len d s c) (hR : Regs start d' s') (hcx : d'.cx = d.cx) :
    LayoutRel start len d' s' c :=
  ⟨hR, hL.iaxLen, fun t => hcx ▸ hL.iax t, hL.iaidLen, hcx ▸ hL.iaid⟩

/-! ## The size limits of symbols -/

/-- The fast decoder's per-symbol limit check (`checkSymbol`) accepts a `w × h` symbol. -/
def SymOk (p : JBIG2.SymbolDict.Params) (w h : Nat) : Prop :=
  JBIG2.SymbolDict.checkSymbol p w h 0 = .ok ()

/-- `checkSymbol` does not depend on the offset it reports. -/
theorem checkSymbol_ok_iff (p : JBIG2.SymbolDict.Params) (w h o : Nat) :
    JBIG2.SymbolDict.checkSymbol p w h o = .ok () ↔ SymOk p w h := by
  unfold SymOk JBIG2.SymbolDict.checkSymbol
  cases p.limits with
  | none => simp
  | some L =>
    simp only [bind, Except.bind, Limits.check, checkBitmapSize]
    by_cases h1 : w ≤ L.get .symbolSide <;> by_cases h2 : h ≤ L.get .symbolSide <;>
      by_cases h3 : w ≤ L.get .pageSide <;> by_cases h4 : h ≤ L.get .pageSide <;>
      by_cases h5 : w * h ≤ L.get .pageArea <;> simp [h1, h2, h3, h4, h5]

/-- Without limits every symbol is accepted. -/
theorem symOk_none {p : JBIG2.SymbolDict.Params} (hl : p.limits = none) (w h : Nat) :
    SymOk p w h := by
  unfold SymOk JBIG2.SymbolDict.checkSymbol; rw [hl]

/-- With limits `L`, the accepted symbols: both sides within `maxSymbolSide` and the bitmap
within `checkBitmapSize`. -/
theorem symOk_some {p : JBIG2.SymbolDict.Params} {L : Limits} (hl : p.limits = some L)
    (w h : Nat) :
    SymOk p w h ↔ w ≤ L.maxSymbolSide ∧ h ≤ L.maxSymbolSide ∧
      checkBitmapSize L w h .symbolDict = .ok () := by
  unfold SymOk JBIG2.SymbolDict.checkSymbol
  rw [hl]
  simp only [bind, Except.bind, Limits.check]
  by_cases h1 : w ≤ L.maxSymbolSide <;> by_cases h2 : h ≤ L.maxSymbolSide <;>
    simp [Limits.get, h1, h2]

/-! ## The dictionary's work (task 6.9) -/

/-- The fast decoder's work check (`checkWork`) accepts the work `n`. -/
def WorkOk (p : JBIG2.SymbolDict.Params) (n : Nat) : Prop :=
  match p.limits with
  | none => True
  | some L => n ≤ L.maxWork

/-- `checkWork` accepts exactly `WorkOk`, whatever offset it reports. -/
theorem checkWork_ok_iff (p : JBIG2.SymbolDict.Params) (n o : Nat) :
    JBIG2.SymbolDict.checkWork p n o = .ok () ↔ WorkOk p n := by
  unfold JBIG2.SymbolDict.checkWork WorkOk
  cases p.limits with
  | none => simp
  | some L => simp [Limits.check_ok_iff, Limits.get]

private theorem workOk_mono {p : JBIG2.SymbolDict.Params} {m n : Nat} (h : WorkOk p n)
    (hle : m ≤ n) : WorkOk p m := by
  unfold WorkOk at h ⊢
  revert h
  cases p.limits with
  | none => intro _; trivial
  | some L => intro h; exact Nat.le_trans hle h

/-- `checkAdd` (before each symbol) accepts exactly the size (`SymOk`) and the work after the
symbol (`WorkOk`). -/
theorem checkAdd_ok_iff (p : JBIG2.SymbolDict.Params) (work w h o : Nat) :
    JBIG2.SymbolDict.checkAdd p work w h o = .ok () ↔ SymOk p w h ∧ WorkOk p (work + w * h) := by
  rw [← checkSymbol_ok_iff p w h o, ← checkWork_ok_iff p _ o]
  unfold JBIG2.SymbolDict.checkAdd
  generalize JBIG2.SymbolDict.checkSymbol p w h o = A
  generalize JBIG2.SymbolDict.checkWork p (work + w * h) o = B
  rcases A with e | ⟨⟩ <;> simp [bind, Except.bind]

/-- Σ w · h over a list of sizes. -/
def sizesWork : List (Nat × Nat) → Nat
  | [] => 0
  | wh :: l => wh.1 * wh.2 + sizesWork l

/-- Every size of the list passes the fast decoder's checks before its symbol (`SymOk`, and
`WorkOk` of the work so far, `work` before the first). -/
def SizesOk (p : JBIG2.SymbolDict.Params) : Nat → List (Nat × Nat) → Prop
  | _, [] => True
  | work, wh :: l => (SymOk p wh.1 wh.2 ∧ WorkOk p (work + wh.1 * wh.2)) ∧
      SizesOk p (work + wh.1 * wh.2) l

private theorem sizesOk_append {p : JBIG2.SymbolDict.Params} :
    ∀ (b : Nat) (l m : List (Nat × Nat)),
      SizesOk p b (l ++ m) ↔ SizesOk p b l ∧ SizesOk p (b + sizesWork l) m
  | b, [], m => by simp [SizesOk, sizesWork]
  | b, wh :: l, m => by
    simp only [List.cons_append, SizesOk, sizesOk_append _ l m, sizesWork, Nat.add_assoc,
      and_assoc]

/-- Without limits every list of sizes passes. -/
theorem sizesOk_none {p : JBIG2.SymbolDict.Params} (hl : p.limits = none) :
    ∀ (b : Nat) (l : List (Nat × Nat)), SizesOk p b l
  | _, [] => trivial
  | b, wh :: l => ⟨⟨symOk_none hl _ _, by unfold WorkOk; rw [hl]; trivial⟩,
      sizesOk_none hl _ l⟩

/-- Every size within the size limits and the total work within `WorkOk`: the list passes. -/
theorem sizesOk_of {p : JBIG2.SymbolDict.Params} :
    ∀ (b : Nat) (l : List (Nat × Nat)), (∀ wh ∈ l, SymOk p wh.1 wh.2) →
      WorkOk p (b + sizesWork l) → SizesOk p b l
  | _, [], _, _ => trivial
  | b, wh :: l, hs, hw => by
    have hw' : WorkOk p (b + wh.1 * wh.2 + sizesWork l) := by
      simpa only [sizesWork, Nat.add_assoc] using hw
    exact ⟨⟨hs wh (List.mem_cons_self ..), workOk_mono hw' (Nat.le_add_right _ _)⟩,
      sizesOk_of _ l (fun x hx => hs x (List.mem_cons_of_mem _ hx)) hw'⟩

private theorem foldl_work (h : Nat) :
    ∀ (a : Nat) (l : List Nat),
      l.foldl (fun a w => a + w * h) a = a + sizesWork (l.map fun w => (w, h))
  | a, [] => by simp [sizesWork]
  | a, w :: l => by
    simp only [List.foldl_cons, List.map_cons, sizesWork, foldl_work h _ l, Nat.add_assoc]

/-- The work of a height class is `sizesWork` of its sizes. -/
theorem classWork_eq (h : Nat) (ws : Array Nat) :
    JBIG2.SymbolDict.classWork h ws = sizesWork (ws.toList.map fun w => (w, h)) := by
  unfold JBIG2.SymbolDict.classWork
  rw [← Array.foldl_toList, foldl_work h 0, Nat.zero_add]

/-- `BRel` is monotone in `bad`. -/
private theorem bRel_mono {α β : Type} {bad bad' : β → Prop} {R : α → β → Prop}
    (hb : ∀ b, bad b → bad' b) :
    ∀ {x : Except Error α} {y : Option β}, BRel bad R x y → BRel bad' R x y
  | .ok _, some _, h => h
  | .error _, none, _ => trivial
  | .ok _, none, h => h.elim
  | .error _, some b, h => hb b h


/-! ## Abstract back ends -/

/-- The fast back end `fs` simulates the spec back end `ss` under `R` for a dictionary without
refinement or aggregation: integers agree, direct-coded symbols agree through `toSpec`, the new
states are related, failures coincide. -/
structure SourceSim {σ τ : Type} (fs : JBIG2.SymbolDict.Source σ)
    (ss : Spec.SymbolDict.Source τ) (R : σ → τ → Prop) : Prop where
  /-- Integer decoding (`none` = OOB on both sides). -/
  int : ∀ t a b, R a b → ERel (fun x y => x.1 = y.1 ∧ R x.2 y.2) (fs.int t a) (ss.int t b)
  /-- Direct-coded symbols. -/
  direct : ∀ w h a b, R a b →
    ERel (fun x y => x.1.toSpec = y.1 ∧ R x.2 y.2) (fs.direct w h a) (ss.direct w h b)

/-- The spec's `addSymbol` appends the width. -/
theorem spec_addSymbol_ws {τ : Type} {p : Spec.SymbolDict.Params}
    {src : Spec.SymbolDict.Source τ} {h : Nat} {prior : List Spec.Bitmap} {w : Nat}
    {ws : List Nat} {bs : List Spec.Bitmap} {s : τ} {r : List Nat × List Spec.Bitmap × τ}
    (hr : Spec.SymbolDict.addSymbol p src h prior w ws bs s = some r) : r.1 = ws ++ [w] := by
  unfold Spec.SymbolDict.addSymbol at hr
  split at hr
  · cases hr; rfl
  · cases hb : Spec.SymbolDict.symbolBitmap p src w h (prior ++ bs) s with
    | none => rw [hb] at hr; cases hr
    | some q => rw [hb] at hr; cases hr; rfl

/-- The spec's class loop only appends widths. -/
theorem spec_classLoop_prefix {τ : Type} {p : Spec.SymbolDict.Params}
    {src : Spec.SymbolDict.Source τ} {h : Nat} {prior : List Spec.Bitmap} :
    ∀ (m : Nat) (symW : Int) (ws : List Nat) (bs : List Spec.Bitmap) (s : τ)
      {r : List Nat × List Spec.Bitmap × τ},
      Spec.SymbolDict.classLoop p src h prior m symW ws bs s = some r → ∃ added, r.1 = ws ++ added
  | 0, symW, ws, bs, s, r, hl => by
    unfold Spec.SymbolDict.classLoop at hl
    split at hl
    · cases hl; exact ⟨[], by simp⟩
    · cases hl
  | m + 1, symW, ws, bs, s, r, hl => by
    unfold Spec.SymbolDict.classLoop at hl
    split at hl
    · cases hl
    · cases hl; exact ⟨[], by simp⟩
    · split at hl; · cases hl
      split at hl; · cases hl
      rename_i r1 hadd
      obtain ⟨added, ha⟩ := spec_classLoop_prefix m _ _ _ _ hl
      have := spec_addSymbol_ws hadd
      simp only at this
      rw [ha, this]
      exact ⟨_, List.append_assoc _ _ _⟩

section Sim

variable {σ τ : Type} {fs : JBIG2.SymbolDict.Source σ} {ss : Spec.SymbolDict.Source τ}
  {R : σ → τ → Prop}

/-- A required value (OOB an error) is simulated. -/
theorem value_sim (hs : SourceSim fs ss R) (t : IntDecode.IAxKind) {a : σ} {b : τ}
    (h : R a b) :
    ERel (fun x y => x.1 = y.1 ∧ R x.2 y.2) (fs.value t a) (ss.value t b) := by
  have h1 := hs.int t a b h
  unfold JBIG2.SymbolDict.Source.value Spec.SymbolDict.Source.value
  revert h1
  generalize fs.int t a = A
  generalize ss.int t b = B
  rcases A with e | ⟨v, a'⟩ <;> rcases B with _ | ⟨w, b'⟩ <;> simp only [eRel_ok_some,
    eRel_error_none, eRel_ok_none, eRel_error_some, imp_self, false_implies]
  rintro ⟨rfl, hr⟩
  cases v <;> simp [hr]

/-- One symbol (6.5.5 step 4 c ii–iii) without refinement/aggregation and outside collective
mode is simulated; the fast side may in addition refuse the size (`SymOk`) or the work after
the symbol (`WorkOk`, `work` the work before it). -/
theorem addSymbol_sim (hs : SourceSim fs ss R) {p : JBIG2.SymbolDict.Params}
    (hr : p.refAgg = false) (hc : p.collective = false) (h w work : Nat)
    (prior : List Spec.Bitmap)
    (ws : Array Nat) (syms : Array JBIG2.Bitmap) (bs : List Spec.Bitmap) {a : σ} {b : τ}
    (hsy : syms.toList.map JBIG2.Bitmap.toSpec = prior ++ bs) (hR : R a b) :
    BRel (fun _ => ¬ (SymOk p w h ∧ WorkOk p (work + w * h)))
      (fun x y => x.1.toList = y.1 ∧ x.2.1.toList.map JBIG2.Bitmap.toSpec = prior ++ y.2.1 ∧
        R x.2.2 y.2.2)
      (JBIG2.SymbolDict.addSymbol p fs h w work ws syms a)
      (Spec.SymbolDict.addSymbol p.toSpec ss h prior w ws.toList bs b) := by
  have hc' : p.toSpec.collective = false := hc
  have hr' : p.toSpec.refAgg = false := hr
  unfold JBIG2.SymbolDict.addSymbol Spec.SymbolDict.addSymbol
  simp only [hc, hc', JBIG2.SymbolDict.symbolBitmap, Spec.SymbolDict.symbolBitmap, hr, hr',
    Bool.false_eq_true, ↓reduceIte]
  have hd := hs.direct w h a b hR
  cases hk : JBIG2.SymbolDict.checkAdd p work w h (fs.offset a) with
  | error e =>
    simp only
    cases ss.direct w h b with
    | none => trivial
    | some _ =>
      simp only [Option.map_some, bRel_error_some]
      rw [← checkAdd_ok_iff p work w h (fs.offset a), hk]
      simp
  | ok u =>
    simp only
    revert hd
    generalize fs.direct w h a = A
    generalize ss.direct w h b = B
    rcases A with e | ⟨bm, a1⟩ <;> rcases B with _ | ⟨sbm, b1⟩ <;> simp only [eRel_ok_some,
      eRel_error_none, eRel_ok_none, eRel_error_some, imp_self, false_implies, Option.map_some,
      Option.map_none, bRel_ok_some, bRel_error_none]
    rintro ⟨rfl, h1⟩
    refine ⟨by simp, ?_, h1⟩
    simp [hsy]


/-- The symbols of a height class (6.5.5 step 4 c) are simulated; the fast side may in
addition refuse a symbol by its checks (`SymOk`, `WorkOk` from `work`), and then the spec's
widths after `ws` fail `SizesOk` from `work`. -/
theorem classLoop_sim (hs : SourceSim fs ss R) {p : JBIG2.SymbolDict.Params}
    (hr : p.refAgg = false) (hc : p.collective = false) (h : Nat) (prior : List Spec.Bitmap) :
    ∀ (m : Nat) (symW : Int) (work : Nat) (ws : Array Nat) (syms : Array JBIG2.Bitmap)
      (bs : List Spec.Bitmap) {a : σ} {b : τ},
      syms.toList.map JBIG2.Bitmap.toSpec = prior ++ bs → R a b →
      BRel (fun r => ∃ added, r.1 = ws.toList ++ added ∧
          ¬ SizesOk p work (added.map fun w => (w, h)))
        (fun x y => x.1.toList = y.1 ∧ x.2.1.toList.map JBIG2.Bitmap.toSpec = prior ++ y.2.1 ∧
          R x.2.2 y.2.2)
        (JBIG2.SymbolDict.classLoop p fs h m symW work ws syms a)
        (Spec.SymbolDict.classLoop p.toSpec ss h prior m symW ws.toList bs b)
  | 0, symW, work, ws, syms, bs, a, b, hsy, hR => by
    rw [JBIG2.SymbolDict.classLoop, Spec.SymbolDict.classLoop]
    have h1 := hs.int .iadw a b hR
    revert h1
    generalize fs.int .iadw a = A
    generalize ss.int .iadw b = B
    rcases A with e | ⟨v, a1⟩ <;> rcases B with _ | ⟨w, b1⟩ <;> simp only [eRel_ok_some,
      eRel_error_none, eRel_ok_none, eRel_error_some, imp_self, false_implies,
      bRel_error_none]
    rintro ⟨rfl, h1⟩
    cases v with
    | none => exact ⟨rfl, hsy, h1⟩
    | some _ => trivial
  | m + 1, symW, work, ws, syms, bs, a, b, hsy, hR => by
    rw [JBIG2.SymbolDict.classLoop, Spec.SymbolDict.classLoop]
    have h1 := hs.int .iadw a b hR
    revert h1
    generalize fs.int .iadw a = A
    generalize ss.int .iadw b = B
    rcases A with e | ⟨v, a1⟩ <;> rcases B with _ | ⟨w, b1⟩ <;> simp only [eRel_ok_some,
      eRel_error_none, eRel_ok_none, eRel_error_some, imp_self, false_implies,
      bRel_error_none]
    rintro ⟨rfl, h1⟩
    cases v with
    | none => exact ⟨rfl, hsy, h1⟩
    | some dw =>
      simp only
      by_cases hn : symW + dw < 0
      · simp [hn]
      · simp only [hn, ↓reduceIte]
        have h2 := addSymbol_sim hs hr hc h (symW + dw).toNat work prior ws syms bs hsy h1
        revert h2
        generalize JBIG2.SymbolDict.addSymbol p fs h (symW + dw).toNat work ws syms a1 = A
        generalize hB : Spec.SymbolDict.addSymbol p.toSpec ss h prior (symW + dw).toNat
          ws.toList bs b1 = B
        rcases A with e | ⟨ws1, syms1, a2⟩ <;> rcases B with _ | ⟨ws1', bs1, b2⟩ <;>
          simp only [bRel_ok_some, bRel_error_none, bRel_ok_none, bRel_error_some, imp_self,
            false_implies]
        · intro hbad
          generalize hC : Spec.SymbolDict.classLoop p.toSpec ss h prior m (symW + dw) ws1' bs1 b2
            = C
          cases C with
          | none => trivial
          | some r =>
            obtain ⟨added, ha⟩ := spec_classLoop_prefix _ _ _ _ _ hC
            have := spec_addSymbol_ws hB
            simp only at this
            refine ⟨(symW + dw).toNat :: added, ?_, fun hok => hbad hok.1⟩
            rw [ha, this]; simp
        · rintro ⟨rfl, hsy2, h2⟩
          have hws := spec_addSymbol_ws hB
          simp only at hws
          refine bRel_mono ?_ (classLoop_sim hs hr hc h prior m _ _ ws1 syms1 bs1 hsy2 h2)
          rintro r ⟨added, ha, hbad⟩
          refine ⟨(symW + dw).toNat :: added, ?_, fun hok => hbad hok.2⟩
          rw [ha, hws]; simp


end Sim

/-- The spec's height loop only appends sizes. -/
theorem spec_heightLoop_prefix {τ : Type} {p : Spec.SymbolDict.Params}
    {src : Spec.SymbolDict.Source τ} :
    ∀ (fuel empties : Nat) (st : Spec.SymbolDict.Loop) (s : τ)
      {r : Spec.SymbolDict.Loop × τ},
      Spec.SymbolDict.heightLoop p src fuel empties st s = some r →
      ∃ added, r.1.sizes = st.sizes ++ added
  | 0, empties, st, s, r, hl => by
    unfold Spec.SymbolDict.heightLoop at hl
    split at hl
    · cases hl; exact ⟨[], by simp⟩
    · cases hl
  | fuel + 1, empties, st, s, r, hl => by
    unfold Spec.SymbolDict.heightLoop at hl
    split at hl
    · cases hl; exact ⟨[], by simp⟩
    · split at hl; · cases hl
      split at hl; · cases hl
      split at hl; · cases hl
      rename_i hh _ _ ws bs s2 hcl
      split at hl; · cases hl
      rename_i bms s3 hfc
      split at hl
      · split at hl
        · cases hl
        · obtain ⟨added, ha⟩ := spec_heightLoop_prefix fuel _ _ _ hl
          simp only [Spec.SymbolDict.Loop.addClass] at ha
          rw [ha]
          exact ⟨_, List.append_assoc _ _ _⟩
      · obtain ⟨added, ha⟩ := spec_heightLoop_prefix fuel _ _ _ hl
        simp only [Spec.SymbolDict.Loop.addClass] at ha
        rw [ha]
        exact ⟨_, List.append_assoc _ _ _⟩

/-- The fast loop variables stand for the spec's: SDINSYMS ++ SDNEWSYMS through `toSpec`, the
same sizes and HCHEIGHT. -/
def LoopRel (p : JBIG2.SymbolDict.Params) (st : JBIG2.SymbolDict.Loop)
    (sst : Spec.SymbolDict.Loop) : Prop :=
  st.syms.toList.map JBIG2.Bitmap.toSpec = p.toSpec.inputSymbols ++ sst.newSyms ∧
    st.sizes.toList = sst.sizes ∧ st.hcHeight = sst.hcHeight

/-- A finished height class keeps the loop variables related. -/
theorem loopRel_addClass {p : JBIG2.SymbolDict.Params} {syms : Array JBIG2.Bitmap}
    {sizes : Array (Nat × Nat)} {hc0 hc1 hh : Nat} {newSyms bs : List Spec.Bitmap}
    {ws : Array Nat}
    (hsy : syms.toList.map JBIG2.Bitmap.toSpec = (p.toSpec.inputSymbols ++ newSyms) ++ bs) :
    LoopRel p (JBIG2.SymbolDict.Loop.addClass ⟨#[], sizes, hc0⟩ hh ws syms)
      (Spec.SymbolDict.Loop.addClass ⟨newSyms, sizes.toList, hc1⟩ hh ws.toList bs) := by
  refine ⟨?_, ?_, rfl⟩
  · simp only [JBIG2.SymbolDict.Loop.addClass, Spec.SymbolDict.Loop.addClass, hsy,
      List.append_assoc]
  · simp [JBIG2.SymbolDict.Loop.addClass, Spec.SymbolDict.Loop.addClass]

section Sim

variable {σ τ : Type} {fs : JBIG2.SymbolDict.Source σ} {ss : Spec.SymbolDict.Source τ}
  {R : σ → τ → Prop}

/-- **The height classes (6.5.5 step 4) are simulated**; the fast side may in addition refuse
a symbol by its checks (`SymOk`, `WorkOk` from `work`), and then the spec's decoded sizes after
the current ones fail `SizesOk` from `work`. -/
theorem heightLoop_sim (hs : SourceSim fs ss R) {p : JBIG2.SymbolDict.Params}
    (hr : p.refAgg = false) (hc : p.collective = false) :
    ∀ (fuel empties work : Nat) (st : JBIG2.SymbolDict.Loop) (sst : Spec.SymbolDict.Loop)
      {a : σ} {b : τ}, LoopRel p st sst → R a b →
      BRel (fun r => ∃ added, r.1.sizes = sst.sizes ++ added ∧ ¬ SizesOk p work added)
        (fun x y => LoopRel p x.1 y.1 ∧ R x.2 y.2)
        (JBIG2.SymbolDict.heightLoop p fs fuel empties work st a)
        (Spec.SymbolDict.heightLoop p.toSpec ss fuel empties sst b)
  | 0, empties, work, ⟨syms, sizes, hc0⟩, ⟨newSyms, ssizes, shc⟩, a, b, ⟨hsy, hsz, hhc⟩,
      hR => by
    simp only at hsy hsz hhc
    subst hsz hhc
    rw [JBIG2.SymbolDict.heightLoop, Spec.SymbolDict.heightLoop]
    have hn : p.toSpec.numNewSyms = p.numNewSyms := rfl
    simp only [hn, Array.length_toList]
    by_cases hle : p.numNewSyms ≤ sizes.size
    · simp only [hle, ↓reduceIte, bRel_ok_some]; exact ⟨⟨hsy, rfl, rfl⟩, hR⟩
    · simp [hle]
  | fuel + 1, empties, work, ⟨syms, sizes, hc0⟩, ⟨newSyms, ssizes, shc⟩, a, b,
      ⟨hsy, hsz, hhc⟩, hR => by
    have hc' : p.toSpec.collective = false := hc
    simp only at hsy hsz hhc
    subst hsz hhc
    rw [JBIG2.SymbolDict.heightLoop, Spec.SymbolDict.heightLoop]
    have hn : p.toSpec.numNewSyms = p.numNewSyms := rfl
    simp only [hn, Array.length_toList]
    by_cases hle : p.numNewSyms ≤ sizes.size
    · simp only [hle, ↓reduceIte, bRel_ok_some]; exact ⟨⟨hsy, rfl, rfl⟩, hR⟩
    · simp only [hle, ↓reduceIte]
      have h1 := value_sim hs .iadh hR
      revert h1
      generalize fs.value .iadh a = A
      generalize ss.value .iadh b = B
      rcases A with e | ⟨dh, a1⟩ <;> rcases B with _ | ⟨dh', b1⟩ <;> simp only [eRel_ok_some,
        eRel_error_none, eRel_ok_none, eRel_error_some, imp_self, false_implies,
        bRel_error_none]
      rintro ⟨rfl, h1⟩
      cases hnh : Spec.SymbolDict.nextHeight hc0 dh with
      | none => simp
      | some hh =>
        simp only
        have h2 := classLoop_sim hs hr hc hh (p.toSpec.inputSymbols ++ newSyms)
          (p.numNewSyms - sizes.size) 0 work #[] syms [] (by rw [hsy, List.append_nil]) h1
        rw [Array.toList_empty] at h2
        revert h2
        generalize JBIG2.SymbolDict.classLoop p fs hh (p.numNewSyms - sizes.size) 0 work #[] syms
          a1 = A
        generalize Spec.SymbolDict.classLoop p.toSpec ss hh (p.toSpec.inputSymbols ++ newSyms)
          (p.numNewSyms - sizes.size) 0 [] [] b1 = B
        rcases A with e | ⟨ws1, syms1, a2⟩ <;> rcases B with _ | ⟨ws1', bs1, b2⟩ <;>
          simp only [bRel_ok_some, bRel_error_none, bRel_ok_none, bRel_error_some, imp_self,
            false_implies]
        · rintro ⟨added0, hw, hbad⟩
          simp only [List.nil_append] at hw
          subst hw
          simp only [Spec.SymbolDict.finishClass, hc', Bool.false_eq_true, ↓reduceIte]
          cases ws1' with
          | nil => exact absurd trivial hbad
          | cons w0 ws0 =>
            simp only
            generalize hC : Spec.SymbolDict.heightLoop p.toSpec ss fuel empties _ b2 = C
            cases C with
            | none => trivial
            | some r =>
              obtain ⟨added, ha⟩ := spec_heightLoop_prefix _ _ _ _ hC
              refine ⟨(w0 :: ws0).map (fun w => (w, hh)) ++ added, ?_, fun hok => hbad
                ((sizesOk_append work _ _).mp hok).1⟩
              rw [ha]
              simp only [Spec.SymbolDict.Loop.addClass, List.append_assoc]
        · rintro ⟨rfl, hsy2, h2⟩
          simp only [JBIG2.SymbolDict.finishClass, Spec.SymbolDict.finishClass, hc, hc',
            Bool.false_eq_true, ↓reduceIte]
          by_cases hw : ws1.size = 0
          · have hnil : ws1.toList = [] := by simpa using hw
            simp only [hw, ↓reduceIte, hnil]
            cases empties with
            | zero => simp
            | succ e =>
              simp only
              have := heightLoop_sim hs hr hc fuel e (work + JBIG2.SymbolDict.classWork hh ws1)
                _ _ (loopRel_addClass (hh := hh) (sizes := sizes)
                (hc0 := hc0) (hc1 := hc0) (ws := ws1) hsy2) h2
              rw [hnil] at this
              refine bRel_mono ?_ this
              rintro r ⟨added, ha, hbad⟩
              refine ⟨added, ?_, ?_⟩
              · rw [ha]; simp [Spec.SymbolDict.Loop.addClass]
              · rw [classWork_eq, hnil] at hbad
                simpa [sizesWork] using hbad
          · obtain ⟨x, xs, hx⟩ : ∃ x xs, ws1.toList = x :: xs := by
              cases hl : ws1.toList with
              | nil => exact absurd (by rw [← Array.length_toList, hl]; rfl) hw
              | cons x xs => exact ⟨x, xs, rfl⟩
            simp only [hw, ↓reduceIte, hx]
            have := heightLoop_sim hs hr hc fuel empties (work + JBIG2.SymbolDict.classWork hh ws1)
              _ _ (loopRel_addClass (hh := hh) (sizes := sizes)
              (hc0 := hc0) (hc1 := hc0) (ws := ws1) hsy2) h2
            rw [hx] at this
            refine bRel_mono ?_ this
            rintro r ⟨added, ha, hbad⟩
            rw [classWork_eq, hx] at hbad
            refine ⟨(x :: xs).map (fun w => (w, hh)) ++ added, ?_, fun hok => hbad
              ((sizesOk_append work _ _).mp hok).2⟩
            rw [ha]
            simp only [Spec.SymbolDict.Loop.addClass, List.append_assoc]

end Sim

/-! ## Exported symbols: indices against flags -/

/-- The indices (from `i`) of the set flags. -/
def flagIdx : Nat → List Bool → List Nat
  | _, [] => []
  | i, f :: fs => if f then i :: flagIdx (i + 1) fs else flagIdx (i + 1) fs

/-- `flagIdx` of a concatenation. -/
theorem flagIdx_append : ∀ (i : Nat) (a b : List Bool),
    flagIdx i (a ++ b) = flagIdx i a ++ flagIdx (i + a.length) b
  | i, [], b => by simp [flagIdx]
  | i, f :: a, b => by
    simp only [List.cons_append, flagIdx, flagIdx_append (i + 1) a b, List.length_cons]
    have : i + 1 + a.length = i + (a.length + 1) := by omega
    rw [this]; split <;> rfl

/-- `flagIdx` of a run of equal flags. -/
theorem flagIdx_replicate : ∀ (i n : Nat) (c : Bool),
    flagIdx i (List.replicate n c) = if c then List.range' i n else []
  | i, 0, c => by cases c <;> rfl
  | i, n + 1, c => by
    simp only [List.replicate_succ, flagIdx, flagIdx_replicate (i + 1) n c]
    cases c <;> simp [List.range'_succ]

/-- `pushRange` appends a range. -/
theorem pushRange_toList : ∀ (acc : Array Nat) (i n : Nat),
    (JBIG2.SymbolDict.pushRange acc i n).toList = acc.toList ++ List.range' i n
  | acc, i, 0 => by simp [JBIG2.SymbolDict.pushRange]
  | acc, i, n + 1 => by
    simp [JBIG2.SymbolDict.pushRange, pushRange_toList _ (i + 1) n, List.range'_succ]

/-- The spec's `selectExported` empties on an empty list. -/
private theorem selectExported_nil (fs : List Bool) :
    Spec.SymbolDict.selectExported [] fs = [] := by
  cases fs <;> rfl

/-- Selecting by flags = looking up the indices of the set flags. -/
theorem selectExported_flagIdx (L : List Spec.Bitmap) :
    ∀ (i : Nat) (fs : List Bool),
      (flagIdx i fs).filterMap (fun j => L[j]?) = Spec.SymbolDict.selectExported (L.drop i) fs
  | i, [] => by
    cases L.drop i <;> rfl
  | i, f :: fs => by
    have ih := selectExported_flagIdx L (i + 1) fs
    by_cases hi : i < L.length
    · have hd := List.drop_eq_getElem_cons hi
      rw [hd]
      cases f <;> simp [flagIdx, Spec.SymbolDict.selectExported, ih, List.getElem?_eq_getElem hi]
    · have hd : L.drop i = [] := List.drop_eq_nil_iff.mpr (by omega)
      have hd1 : L.drop (i + 1) = [] := List.drop_eq_nil_iff.mpr (by omega)
      rw [hd1, selectExported_nil] at ih
      rw [hd, selectExported_nil]
      cases f <;> simp [flagIdx, ih, List.getElem?_eq_none (Nat.le_of_not_lt hi)]

section Sim

variable {σ τ : Type} {fs : JBIG2.SymbolDict.Source σ} {ss : Spec.SymbolDict.Source τ}
  {R : σ → τ → Prop}

/-- **The export runs (6.5.10) are simulated**: the fast indices are those of the spec's set
flags. -/
theorem exportLoop_sim (hs : SourceSim fs ss R) (total : Nat) :
    ∀ (fuel index : Nat) (cur : Bool) (idx : Array Nat) (flags : List Bool) {a : σ} {b : τ},
      idx.toList = flagIdx 0 flags → flags.length = index → R a b →
      ERel (fun x y => x.1.toList = flagIdx 0 y.1 ∧ R x.2 y.2)
        (JBIG2.SymbolDict.exportLoop fs total fuel index cur idx a)
        (Spec.SymbolDict.exportLoop ss total fuel index cur flags b)
  | 0, index, cur, idx, flags, a, b, hidx, hlen, hR => by
    rw [JBIG2.SymbolDict.exportLoop, Spec.SymbolDict.exportLoop]
    simp only [eRel_error_none]
  | fuel + 1, index, cur, idx, flags, a, b, hidx, hlen, hR => by
    rw [JBIG2.SymbolDict.exportLoop, Spec.SymbolDict.exportLoop]
    have h1 := value_sim hs .iaex hR
    revert h1
    generalize fs.value .iaex a = A
    generalize ss.value .iaex b = B
    rcases A with e | ⟨run, a1⟩ <;> rcases B with _ | ⟨run', b1⟩ <;> simp only [eRel_ok_some,
      eRel_error_none, eRel_ok_none, eRel_error_some, imp_self, false_implies]
    rintro ⟨rfl, h1⟩
    by_cases hb : run < 0 ∨ total < index + run.toNat
    · simp only [hb, ↓reduceIte, eRel_error_none]
    · simp only [hb, ↓reduceIte]
      have placed : (if cur then JBIG2.SymbolDict.pushRange idx index run.toNat else idx).toList =
          flagIdx 0 (flags ++ List.replicate run.toNat cur) := by
        cases cur <;> simp [pushRange_toList, flagIdx_append, flagIdx_replicate, hidx, hlen]
      by_cases done : index + run.toNat = total
      · simp only [done, ↓reduceIte, eRel_ok_some]
        exact ⟨placed, h1⟩
      · simp only [done, ↓reduceIte]
        exact exportLoop_sim hs total fuel _ _ _ _ placed (by simp [hlen]) h1

end Sim

/-- The new symbols of the fast result (after the inputs) stand for the spec's. -/
theorem newSymbols_toSpec {p : JBIG2.SymbolDict.Params} {syms : Array JBIG2.Bitmap}
    {newSyms : List Spec.Bitmap}
    (hsy : syms.toList.map JBIG2.Bitmap.toSpec = p.toSpec.inputSymbols ++ newSyms) :
    (syms.extract p.inputSymbols.size syms.size).toList.map JBIG2.Bitmap.toSpec = newSyms := by
  have hl := congrArg List.length hsy
  simp only [List.length_map, Array.length_toList, List.length_append] at hl
  have hin : p.toSpec.inputSymbols.length = p.inputSymbols.size := by
    simp [JBIG2.SymbolDict.Params.toSpec]
  rw [Array.toList_extract, List.extract_eq_take_drop, List.map_take, List.map_drop, hsy,
    ← hin, List.drop_left]
  apply List.take_of_length_le
  omega

/-- `finish` (the result and the SDNUMEXSYMS check) is simulated. -/
theorem finish_sim (p : JBIG2.SymbolDict.Params) {st : JBIG2.SymbolDict.Loop}
    {sst : Spec.SymbolDict.Loop} {idx : Array Nat} {flags : List Bool} (o : Nat)
    (hst : LoopRel p st sst) (hidx : idx.toList = flagIdx 0 flags) :
    ERel (fun x y => x.toSpec = y) (JBIG2.SymbolDict.finish p st idx o)
      (Spec.SymbolDict.finish p.toSpec sst flags) := by
  have hex : (idx.filterMap (st.syms[·]?)).toList.map JBIG2.Bitmap.toSpec =
      Spec.SymbolDict.selectExported (p.toSpec.inputSymbols ++ sst.newSyms) flags := by
    have hs0 := selectExported_flagIdx (st.syms.toList.map JBIG2.Bitmap.toSpec) 0 flags
    rw [List.drop_zero] at hs0
    rw [← hst.1, ← hs0, Array.toList_filterMap, hidx, List.map_filterMap]
    congr 1
    funext j
    simp [List.getElem?_map]
  have hlen : (idx.filterMap (st.syms[·]?)).size =
      (Spec.SymbolDict.selectExported (p.toSpec.inputSymbols ++ sst.newSyms) flags).length := by
    rw [← hex, List.length_map, Array.length_toList]
  unfold JBIG2.SymbolDict.finish Spec.SymbolDict.finish
  have hn : p.toSpec.numExSyms = p.numExSyms := rfl
  simp only [hn, ← hlen]
  by_cases hs : (idx.filterMap (st.syms[·]?)).size = p.numExSyms
  · simp only [hs, ↓reduceIte, eRel_ok_some, JBIG2.SymbolDict.Result.toSpec,
      JBIG2.SymbolDict.Result.newSymbols]
    rw [hex, newSymbols_toSpec hst.1, hst.2.1]
  · simp [hs]

section Sim

variable {σ τ : Type} {fs : JBIG2.SymbolDict.Source σ} {ss : Spec.SymbolDict.Source τ}
  {R : σ → τ → Prop}

/-- **The procedure (6.5.5) is simulated** over related back ends, without refinement or
aggregation and outside collective mode: both succeed with the result equal through `toSpec`
and the states related, or both fail — except that the fast side may refuse a symbol size
(`SymOk`, only with `limits = some _`), which then is one of the spec's decoded sizes. -/
theorem decode_sim (hs : SourceSim fs ss R) {p : JBIG2.SymbolDict.Params}
    (hr : p.refAgg = false) (hc : p.collective = false) {a : σ} {b : τ} (hR : R a b) :
    BRel (fun r => ¬ SizesOk p 0 r.1.sizes)
      (fun x y => x.1.toSpec = y.1 ∧ R x.2 y.2)
      (JBIG2.SymbolDict.decode p fs a) (Spec.SymbolDict.decode p.toSpec ss b) := by
  unfold JBIG2.SymbolDict.decode Spec.SymbolDict.decode
  have h1 := heightLoop_sim hs hr hc (heightClassFuel p.numNewSyms) (emptyClassLimit p.numNewSyms) 0
    ⟨p.inputSymbols, #[], 0⟩ ⟨[], [], 0⟩ ⟨by simp [JBIG2.SymbolDict.Params.toSpec], rfl, rfl⟩ hR
  have hn : p.toSpec.numNewSyms = p.numNewSyms := rfl
  rw [hn, JBIG2.SymbolDict.Params.total_toSpec]
  revert h1
  generalize JBIG2.SymbolDict.heightLoop p fs (heightClassFuel p.numNewSyms) (emptyClassLimit p.numNewSyms) 0
    ⟨p.inputSymbols, #[], 0⟩ a = A
  generalize Spec.SymbolDict.heightLoop p.toSpec ss (heightClassFuel p.numNewSyms) (emptyClassLimit p.numNewSyms)
    ⟨[], [], 0⟩ b = B
  rcases A with e | ⟨st, a1⟩ <;> rcases B with _ | ⟨sst, b1⟩ <;>
    simp only [bRel_ok_some, bRel_error_none, bRel_ok_none, bRel_error_some, imp_self,
      false_implies]
  · rintro ⟨added, hadd, hbad⟩
    simp only [List.nil_append] at hadd
    generalize Spec.SymbolDict.exportLoop ss p.total (exportRunLimit p.total) 0 false [] b1 = E
    rcases E with _ | ⟨flags, b2⟩
    · trivial
    · simp only
      generalize hF : Spec.SymbolDict.finish p.toSpec sst flags = F
      cases F with
      | none => trivial
      | some q =>
        simp only [Option.map_some, bRel_error_some]
        have : q.sizes = sst.sizes := by
          unfold Spec.SymbolDict.finish at hF
          split at hF
          · cases hF; rfl
          · cases hF
        rw [this, hadd]
        exact hbad
  · rintro ⟨hst, h1⟩
    have h2 := exportLoop_sim hs p.total (exportRunLimit p.total) 0 false #[] [] rfl rfl h1
    revert h2
    generalize JBIG2.SymbolDict.exportLoop fs p.total (exportRunLimit p.total) 0 false #[] a1 = A
    generalize Spec.SymbolDict.exportLoop ss p.total (exportRunLimit p.total) 0 false [] b1 = B
    rcases A with e | ⟨idx, a2⟩ <;> rcases B with _ | ⟨flags, b2⟩ <;> simp only [eRel_ok_some,
      eRel_error_none, eRel_ok_none, eRel_error_some, imp_self, false_implies, bRel_error_none]
    rintro ⟨hidx, h2⟩
    have h3 := finish_sim p (fs.offset a2) hst hidx
    revert h3
    generalize JBIG2.SymbolDict.finish p st idx (fs.offset a2) = A
    generalize Spec.SymbolDict.finish p.toSpec sst flags = B
    rcases A with e | r <;> rcases B with _ | sr <;> simp only [eRel_ok_some,
      eRel_error_none, eRel_ok_none, eRel_error_some, imp_self, false_implies, bRel_error_none,
      bRel_ok_none, Option.map_some, Option.map_none, bRel_ok_some]
    rintro rfl
    exact ⟨rfl, h2⟩

end Sim

/-! ## The arithmetic back end (SDREFAGG = 0) -/

/-- The state relation of the arithmetic back ends: C3's `LayoutRel` (base 0) between the fast
`Dec` and the spec MQ state with the integer context lists, C2's `CxRel` between the separate
generic context array and the spec's generic list, and the spec refinement contexts equal to
`gr` (never touched without refinement/aggregation). -/
def ArithRel (start len : Nat) (gr : Spec.MQ.Contexts) (a : JBIG2.SymbolDict.ArithState)
    (b : Spec.SymbolDict.ArithState) : Prop :=
  LayoutRel start len a.d b.mq b.ints ∧ CxRel a.gb b.gb ∧ b.gr = gr

/-- **The arithmetic back ends simulate each other** (SDREFAGG = 0, SBSYMCODELEN ≤ 63): integers
by `call_layout`; a direct symbol by C6 on the decoder with the generic array swapped in, the
integer array swapped back afterwards. -/
theorem arith_sim {start : Nat} {p : JBIG2.SymbolDict.Params} (hr : p.refAgg = false)
    (hlen : p.codeLen ≤ 63) (gr : Spec.MQ.Contexts) :
    SourceSim (JBIG2.SymbolDict.arithSource p) (Spec.SymbolDict.arithSource p.toSpec)
      (ArithRel start p.codeLen gr) where
  int t a b h := by
    obtain ⟨e, h'⟩ := call_layout hlen h.1 (.iax t)
    simp only [JBIG2.SymbolDict.arithSource, Spec.SymbolDict.arithSource,
      JBIG2.SymbolDict.refineContextCount_noRefAgg hr, Nat.zero_add,
      JBIG2.SymbolDict.Params.codeLen_toSpec, eRel_ok_some]
    exact ⟨e, h', h.2.1, h.2.2⟩
  direct w h a b hR := by
    obtain ⟨d, gb⟩ := a
    obtain ⟨hL, hg, hgr⟩ := hR
    have hrel := JBIG2.Spec.GenericEquiv.c6_generic_fast_rel
      (JBIG2.SymbolDict.genericParams p w h) (rel_swapIn hL.regs hg)
    have e : (JBIG2.SymbolDict.genericParams p w h).toSpec =
        Spec.SymbolDict.genericParams p.toSpec w h := rfl
    rw [e] at hrel
    simp only [JBIG2.SymbolDict.arithSource, Spec.SymbolDict.arithSource]
    revert hrel
    generalize JBIG2.Generic.decode (JBIG2.SymbolDict.genericParams p w h) { d with cx := gb } = A
    generalize Spec.Generic.decode (Spec.SymbolDict.genericParams p.toSpec w h) b.mq b.gb = B
    intro hrel
    cases hrel with
    | none => simp
    | @some x y hxy =>
      obtain ⟨bm, d'⟩ := x
      simp only [Option.map_some, eRel_ok_some]
      exact ⟨hxy.1, layoutRel_of hL (regs_swapOut hxy.2 d.cx) rfl, hxy.2.cx, hgr⟩

/-! ## C9, symbol dictionaries, arithmetic, SDREFAGG = 0 -/

/-- **C9 (symbol dictionary, arithmetic, SDREFAGG = 0), with the fast decoder's limits.** From
a fast decoder related to the spec MQ state and integer context lists (`LayoutRel`) and a
generic context array related to the spec's generic list (`CxRel`), the fast `decodeArith`
and the spec `decodeArith` both succeed — the result equal through `Result.toSpec` (exported
symbols, new symbols, sizes), the final states related (`ArithRel`) — or both fail; except
that the fast decoder may refuse a symbol size by its limits (`SymOk`), which is then one of
the spec's decoded sizes. SDHUFF = 1 fails on both sides. -/
theorem c9_symbolDict_fast_brel {start : Nat} (p : JBIG2.SymbolDict.Params)
    (hr : p.refAgg = false) (hlen : p.codeLen ≤ 63) {d : Dec} {s : Spec.MQ.State}
    {ints : IntCxs} {gb : ByteArray} {gbs : Spec.MQ.Contexts} (gr : Spec.MQ.Contexts)
    (h : LayoutRel start p.codeLen d s ints) (hg : CxRel gb gbs) :
    BRel (fun y => ¬ SizesOk p 0 y.1.sizes)
      (fun x y => x.1.toSpec = y.1 ∧ ArithRel start p.codeLen gr x.2 y.2)
      (JBIG2.SymbolDict.decodeArith p d gb) (Spec.SymbolDict.decodeArith p.toSpec s ints gbs gr) := by
  unfold JBIG2.SymbolDict.decodeArith Spec.SymbolDict.decodeArith
  cases hh : p.huff
  · have hh' : p.toSpec.huff = false := hh
    have hc : p.collective = false := by simp [JBIG2.SymbolDict.Params.collective, hh]
    simp only [hh', Bool.false_eq_true, ↓reduceIte]
    exact decode_sim (arith_sim hr hlen gr) hr hc ⟨h, hg, rfl⟩
  · have hh' : p.toSpec.huff = true := hh
    simp [hh']

/-- **C9 (symbol dictionary, arithmetic, SDREFAGG = 0), errors included** (no limits, as the
specification): both succeed with the result equal through `toSpec` and the final states
related, or both fail. -/
theorem c9_symbolDict_fast_rel {start : Nat} (p : JBIG2.SymbolDict.Params)
    (hr : p.refAgg = false) (hl : p.limits = none) (hlen : p.codeLen ≤ 63) {d : Dec}
    {s : Spec.MQ.State} {ints : IntCxs} {gb : ByteArray} {gbs : Spec.MQ.Contexts}
    (gr : Spec.MQ.Contexts) (h : LayoutRel start p.codeLen d s ints) (hg : CxRel gb gbs) :
    ERel (fun x y => x.1.toSpec = y.1 ∧ ArithRel start p.codeLen gr x.2 y.2)
      (JBIG2.SymbolDict.decodeArith p d gb) (Spec.SymbolDict.decodeArith p.toSpec s ints gbs gr) :=
  (c9_symbolDict_fast_brel p hr hlen gr h hg).toERel
    (fun _ hb => hb (sizesOk_none hl _ _))

/-- **C9 (symbol dictionary): fast = spec** on the result (exported symbols, new symbols and
sizes through `Result.toSpec`), as `Option`s (both `none` together). -/
theorem c9_symbolDict_fast_eq {start : Nat} (p : JBIG2.SymbolDict.Params)
    (hr : p.refAgg = false) (hl : p.limits = none) (hlen : p.codeLen ≤ 63) {d : Dec}
    {s : Spec.MQ.State} {ints : IntCxs} {gb : ByteArray} {gbs : Spec.MQ.Contexts}
    (gr : Spec.MQ.Contexts) (h : LayoutRel start p.codeLen d s ints) (hg : CxRel gb gbs) :
    (JBIG2.SymbolDict.decodeArith p d gb).toOption.map (·.1.toSpec) =
      (Spec.SymbolDict.decodeArith p.toSpec s ints gbs gr).map (·.1) := by
  have h1 := c9_symbolDict_fast_rel p hr hl hlen gr h hg
  revert h1
  generalize JBIG2.SymbolDict.decodeArith p d gb = A
  generalize Spec.SymbolDict.decodeArith p.toSpec s ints gbs gr = B
  rcases A with e | ⟨r, st⟩ <;> rcases B with _ | ⟨sr, sst⟩ <;> simp only [eRel_ok_some,
    eRel_error_none, eRel_ok_none, eRel_error_some, false_implies, Option.map_some,
    Option.map_none, forall_const, Except.toOption]
  rintro ⟨h1, -⟩
  rw [h1]

/-- **C9 errors:** the fast decoder (no limits) fails exactly when the specification does. -/
theorem c9_symbolDict_error_iff {start : Nat} (p : JBIG2.SymbolDict.Params)
    (hr : p.refAgg = false) (hl : p.limits = none) (hlen : p.codeLen ≤ 63) {d : Dec}
    {s : Spec.MQ.State} {ints : IntCxs} {gb : ByteArray} {gbs : Spec.MQ.Contexts}
    (gr : Spec.MQ.Contexts) (h : LayoutRel start p.codeLen d s ints) (hg : CxRel gb gbs) :
    (∃ e, JBIG2.SymbolDict.decodeArith p d gb = .error e) ↔
      Spec.SymbolDict.decodeArith p.toSpec s ints gbs gr = none :=
  (c9_symbolDict_fast_rel p hr hl hlen gr h hg).error_iff

/-- **C9 soundness** (any limits): a fast success is a spec success with the same result
through `toSpec` and related final states. -/
theorem c9_symbolDict_fast_some {start : Nat} {p : JBIG2.SymbolDict.Params}
    (hr : p.refAgg = false) (hlen : p.codeLen ≤ 63) {d : Dec} {s : Spec.MQ.State}
    {ints : IntCxs} {gb : ByteArray} {gbs : Spec.MQ.Contexts} {gr : Spec.MQ.Contexts}
    (h : LayoutRel start p.codeLen d s ints) (hg : CxRel gb gbs)
    {r : JBIG2.SymbolDict.Result} {st : JBIG2.SymbolDict.ArithState}
    (hd : JBIG2.SymbolDict.decodeArith p d gb = .ok (r, st)) :
    ∃ sst, Spec.SymbolDict.decodeArith p.toSpec s ints gbs gr = some (r.toSpec, sst) ∧
      ArithRel start p.codeLen gr st sst := by
  have h1 := c9_symbolDict_fast_brel p hr hlen gr h hg
  rw [hd] at h1
  revert h1
  generalize Spec.SymbolDict.decodeArith p.toSpec s ints gbs gr = B
  rcases B with _ | ⟨sr, sst⟩ <;> simp only [bRel_ok_none, bRel_ok_some, false_implies]
  rintro ⟨rfl, h2⟩
  exact ⟨sst, rfl, h2⟩

/-- **C9 completeness with limits (rule 5):** whenever the specification decodes, every
decoded symbol size passes the fast decoder's limits and the dictionary's work (Σ w · h of the
decoded sizes) is within `maxWork`, the fast decoder succeeds with the same result. -/
theorem c9_symbolDict_complete_limits {start : Nat} {p : JBIG2.SymbolDict.Params}
    (hr : p.refAgg = false) (hlen : p.codeLen ≤ 63) {d : Dec} {s : Spec.MQ.State}
    {ints : IntCxs} {gb : ByteArray} {gbs : Spec.MQ.Contexts} {gr : Spec.MQ.Contexts}
    (h : LayoutRel start p.codeLen d s ints) (hg : CxRel gb gbs)
    {sr : Spec.SymbolDict.Result × Spec.SymbolDict.ArithState}
    (hs : Spec.SymbolDict.decodeArith p.toSpec s ints gbs gr = some sr)
    (hsz : ∀ wh ∈ sr.1.sizes, SymOk p wh.1 wh.2) (hw : WorkOk p (sizesWork sr.1.sizes)) :
    ∃ r st, JBIG2.SymbolDict.decodeArith p d gb = .ok (r, st) ∧ r.toSpec = sr.1 ∧
      ArithRel start p.codeLen gr st sr.2 := by
  have h1 := c9_symbolDict_fast_brel p hr hlen gr h hg
  rw [hs] at h1
  revert h1
  generalize JBIG2.SymbolDict.decodeArith p d gb = A
  rcases A with e | ⟨r, st⟩ <;> simp only [bRel_ok_some, bRel_error_some]
  · intro hb
    exact absurd (sizesOk_of 0 _ hsz (by rw [Nat.zero_add]; exact hw)) hb
  · rintro ⟨h1, h2⟩
    exact ⟨r, st, rfl, h1, h2⟩

/-- **C9 completeness (rule 5)** without limits: whenever the specification decodes, the fast
decoder succeeds with the same result. -/
theorem c9_symbolDict_complete {start : Nat} {p : JBIG2.SymbolDict.Params}
    (hr : p.refAgg = false) (hl : p.limits = none) (hlen : p.codeLen ≤ 63) {d : Dec}
    {s : Spec.MQ.State} {ints : IntCxs} {gb : ByteArray} {gbs : Spec.MQ.Contexts}
    {gr : Spec.MQ.Contexts} (h : LayoutRel start p.codeLen d s ints) (hg : CxRel gb gbs)
    {sr : Spec.SymbolDict.Result × Spec.SymbolDict.ArithState}
    (hs : Spec.SymbolDict.decodeArith p.toSpec s ints gbs gr = some sr) :
    ∃ r st, JBIG2.SymbolDict.decodeArith p d gb = .ok (r, st) ∧ r.toSpec = sr.1 ∧
      ArithRel start p.codeLen gr st sr.2 :=
  c9_symbolDict_complete_limits hr hlen h hg hs (fun _ _ => symOk_none hl _ _)
    (by unfold WorkOk; rw [hl]; trivial)

/-! ## Segment level -/

/-- `checkDict` succeeds only with SBSYMCODELEN ≤ 63. -/
theorem checkDict_codeLen {L : Limits} {hdr : SymbolDictHeader} {n o : Nat}
    (h : JBIG2.SymbolDict.checkDict L hdr n o = .ok ()) :
    Spec.SymbolDict.ceilLog2 (n + hdr.numNewSyms) ≤ 63 := by
  unfold JBIG2.SymbolDict.checkDict at h
  simp only [bind, Except.bind, Limits.check, pure, Except.pure] at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h
  · assumption
  · cases h

/-- The arithmetic entry of `decodeRegion` once its checks have passed. -/
private theorem decodeRegion_eq (L : Limits) (hdr : SymbolDictHeader)
    (inputs : Array JBIG2.Bitmap) (r : JBIG2.Reader) (hh : hdr.flags.huff = false)
    (hc : JBIG2.SymbolDict.checkDict L hdr inputs.size r.pos = .ok ()) :
    JBIG2.SymbolDict.decodeRegion L hdr inputs r =
      JBIG2.SymbolDict.decodeArith (JBIG2.SymbolDict.Params.ofHeader hdr inputs (some L))
        (Dec.ofReader r (JBIG2.SymbolDict.freshContexts
          (JBIG2.SymbolDict.Params.ofHeader hdr inputs (some L))))
        (JBIG2.SymbolDict.freshGeneric (JBIG2.SymbolDict.Params.ofHeader hdr inputs (some L))) := by
  simp only [JBIG2.SymbolDict.decodeRegion, hh, hc]
  rfl

/-- `decodeRegion` succeeds only after its checks. -/
private theorem decodeRegion_checks {L : Limits} {hdr : SymbolDictHeader}
    {inputs : Array JBIG2.Bitmap} {r : JBIG2.Reader}
    {x : JBIG2.SymbolDict.Result × JBIG2.SymbolDict.ArithState}
    (h : JBIG2.SymbolDict.decodeRegion L hdr inputs r = .ok x) :
    hdr.flags.huff = false ∧ JBIG2.SymbolDict.checkDict L hdr inputs.size r.pos = .ok () := by
  unfold JBIG2.SymbolDict.decodeRegion at h
  cases hh : hdr.flags.huff
  · simp only [hh] at h
    cases hc : JBIG2.SymbolDict.checkDict L hdr inputs.size r.pos with
    | error e => rw [hc] at h; cases h
    | ok u => exact ⟨rfl, rfl⟩
  · simp only [hh] at h
    cases h

/-- The fresh start of a dictionary without refinement/aggregation is related to the spec's
fresh start on the dictionary's coded bytes: integers by `LayoutRel`, generic contexts by
`CxRel`. -/
theorem fresh_rel {p : JBIG2.SymbolDict.Params} (hr : p.refAgg = false) (r : JBIG2.Reader) :
    LayoutRel r.pos p.codeLen (Dec.ofReader r (JBIG2.SymbolDict.freshContexts p))
      (Spec.MQ.initdec (JBIG2.Spec.MQEquiv.segment r.data r.pos r.stop))
      (IntCxs.fresh p.codeLen) ∧
    CxRel (JBIG2.SymbolDict.freshGeneric p)
      (Spec.MQ.freshContexts (Spec.SymbolDict.genericContextCount p.toSpec)) := by
  refine ⟨?_, JBIG2.Spec.MQEquiv.freshContexts_rel _⟩
  have e : JBIG2.SymbolDict.freshContexts p = IntDecode.freshIntContexts p.codeLen := by
    unfold JBIG2.SymbolDict.freshContexts JBIG2.SymbolDict.contextsSize
      IntDecode.freshIntContexts
    rw [JBIG2.SymbolDict.refineContextCount_noRefAgg hr, Nat.zero_add]
  rw [e]
  exact layoutRel_init r.data r.pos r.stop p.codeLen

/-- `decodeArithFresh` of the header's parameters is the spec decoder from the fresh start. -/
private theorem decodeArithFresh_eq (hdr : SymbolDictHeader) (inputs : Array JBIG2.Bitmap)
    (L : Option Limits) (data : List UInt8) :
    Spec.SymbolDict.decodeArithFresh
        (Spec.SymbolDict.Params.ofHeader hdr (inputs.toList.map JBIG2.Bitmap.toSpec)) data =
      (Spec.SymbolDict.decodeArith (JBIG2.SymbolDict.Params.ofHeader hdr inputs L).toSpec
        (Spec.MQ.initdec data) (IntCxs.fresh (JBIG2.SymbolDict.Params.ofHeader hdr inputs L).codeLen)
        (Spec.MQ.freshContexts
          (Spec.SymbolDict.genericContextCount (JBIG2.SymbolDict.Params.ofHeader hdr inputs L).toSpec))
        (Spec.MQ.freshContexts (Spec.SymbolDict.refineContextCount
          (JBIG2.SymbolDict.Params.ofHeader hdr inputs L).toSpec))).map (·.1) := by
  rw [← JBIG2.SymbolDict.Params.codeLen_toSpec, JBIG2.SymbolDict.Params.toSpec_ofHeader]
  rfl

/-- **C9 at the segment level (symbol dictionary, arithmetic, SDREFAGG = 0).** A successful
`decodeRegion` returns the specification's `decodeArithFresh` of the dictionary's coded bytes
`[r.pos, r.stop)` (with the header's parameters on the abstracted input symbols). -/
theorem c9_symbolDict_decodeRegion (L : Limits) (hdr : SymbolDictHeader)
    (inputs : Array JBIG2.Bitmap) (r : JBIG2.Reader) (hr : hdr.flags.refAgg = false)
    {res : JBIG2.SymbolDict.Result} {st : JBIG2.SymbolDict.ArithState}
    (h : JBIG2.SymbolDict.decodeRegion L hdr inputs r = .ok (res, st)) :
    Spec.SymbolDict.decodeArithFresh
        (Spec.SymbolDict.Params.ofHeader hdr (inputs.toList.map JBIG2.Bitmap.toSpec))
        (JBIG2.Spec.MQEquiv.segment r.data r.pos r.stop) = some res.toSpec := by
  obtain ⟨hh, hc⟩ := decodeRegion_checks h
  have hlen : (JBIG2.SymbolDict.Params.ofHeader hdr inputs (some L)).codeLen ≤ 63 :=
    checkDict_codeLen hc
  rw [decodeRegion_eq L hdr inputs r hh hc] at h
  have hp := fresh_rel (p := JBIG2.SymbolDict.Params.ofHeader hdr inputs (some L)) hr r
  obtain ⟨sst, e, -⟩ := c9_symbolDict_fast_some
    (gr := Spec.MQ.freshContexts (Spec.SymbolDict.refineContextCount
      (JBIG2.SymbolDict.Params.ofHeader hdr inputs (some L)).toSpec)) hr hlen hp.1 hp.2 h
  rw [decodeArithFresh_eq hdr inputs (some L), e]
  rfl

/-- **C9 completeness at the segment level (rule 5).** With SDHUFF = 0, SDREFAGG = 0, the
dictionary's counts accepted by `checkDict`, every decoded symbol size within the limits
(`maxSymbolSide` and `checkBitmapSize`, which the fast decoder checks before allocating each
symbol) and the dictionary's work Σ w · h within `maxWork` (checked before each symbol, task
6.9), `decodeRegion` succeeds whenever the specification decodes the dictionary's coded
bytes, with the same result. -/
theorem c9_symbolDict_decodeRegion_complete (L : Limits) (hdr : SymbolDictHeader)
    (inputs : Array JBIG2.Bitmap) (r : JBIG2.Reader) (hh : hdr.flags.huff = false)
    (hr : hdr.flags.refAgg = false)
    (hc : JBIG2.SymbolDict.checkDict L hdr inputs.size r.pos = .ok ())
    {sres : Spec.SymbolDict.Result}
    (hs : Spec.SymbolDict.decodeArithFresh
        (Spec.SymbolDict.Params.ofHeader hdr (inputs.toList.map JBIG2.Bitmap.toSpec))
        (JBIG2.Spec.MQEquiv.segment r.data r.pos r.stop) = some sres)
    (hsz : ∀ wh ∈ sres.sizes, wh.1 ≤ L.maxSymbolSide ∧ wh.2 ≤ L.maxSymbolSide ∧
      checkBitmapSize L wh.1 wh.2 .symbolDict = .ok ())
    (hw : sizesWork sres.sizes ≤ L.maxWork) :
    ∃ res st, JBIG2.SymbolDict.decodeRegion L hdr inputs r = .ok (res, st) ∧
      res.toSpec = sres := by
  have hlen : (JBIG2.SymbolDict.Params.ofHeader hdr inputs (some L)).codeLen ≤ 63 :=
    checkDict_codeLen hc
  rw [decodeRegion_eq L hdr inputs r hh hc]
  have hp := fresh_rel (p := JBIG2.SymbolDict.Params.ofHeader hdr inputs (some L)) hr r
  rw [decodeArithFresh_eq hdr inputs (some L)] at hs
  revert hs
  generalize hB : Spec.SymbolDict.decodeArith _ _ _ _ _ = B
  rcases B with _ | sr <;> simp only [Option.map_none, Option.map_some, reduceCtorEq,
    Option.some.injEq, false_implies]
  rintro rfl
  obtain ⟨res, st, e, h1, -⟩ := c9_symbolDict_complete_limits hr hlen hp.1 hp.2 hB
    (fun wh hwh => (symOk_some rfl wh.1 wh.2).mpr (hsz wh hwh)) hw
  exact ⟨res, st, e, h1⟩
end JBIG2.Spec.SymbolDictEquiv
