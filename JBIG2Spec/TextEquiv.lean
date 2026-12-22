import JBIG2.Text
import JBIG2Spec.IntCodeEquiv
import JBIG2Spec.CombineEquiv

/-!
# C9 for text regions: arithmetic, without refinement (fast = spec, errors included)

Plan.md §4 (C9), §5.2 "Symbol dictionaries and text regions"; T.88 (08/2018) 6.4 (the text
region decoding procedure, 6.4.5 – 6.4.10) with SBHUFF = 0 and SBREFINE = 0. The fast decoder
`JBIG2.Text` (`JBIG2/Text.lean`) mirrors the specification `JBIG2.Spec.Text`
(`JBIG2Spec/Text.lean`) function by function; this module relates them one to one.

## Shape

1. **Over abstract back ends.** `ERel R` relates an `Except Error` result to an `Option`
   result: `.ok a` with `some b` and `R a b`, or `.error _` with `none` — nothing else (errors
   coincide exactly). `SourceSim fs ss R` says that a fast back end `fs` simulates a spec back
   end `ss` under a state relation `R`: every integer and every symbol ID decoded from related
   states is equal, the new states are related, and one fails exactly when the other does. The
   procedure is then simulated step by step for SBREFINE = 0 (`readCurT_sim`,
   `instanceBitmap_sim`, `place_toSpec` — placement is C5's `c5_combine` —, `instanceStep_sim`,
   `startStrip_sim`, `stripLoop_sim`, `decodeLoop_sim`, `decodeWith_sim`): the fast loop
   variables abstract (`Loop.toSpec`, SBREG through `Bitmap.toSpec`) to the spec's. This layer
   does not depend on the coder (8.2 can reuse it for the Huffman back end).
2. **The arithmetic back end.** Without refinement the refinement context count is 0, so the
   fast integer contexts are exactly in `JBIG2.IntDecode`'s layout; the state relation is C3's
   `LayoutRel` between the `Dec` and the spec MQ state with the integer context lists, plus
   "the refinement contexts are untouched". `arith_sim` is `call_layout` for each `IAx` and
   `IAID` call (`len ≤ 63`).
3. **Headlines.** `c9_text_fast_rel` (from related states: `ERel` between `decodeE` and
   `Spec.Text.decodeArith`, final states related), `c9_text_fast_eq` (the bitmaps as
   `Option`s), `c9_text_error_iff` (fast `.error` ↔ spec `none`), `c9_text_fast_some`,
   `c9_text_complete` (rule 5: the spec succeeds ⇒ the fast decoder succeeds); at the segment
   level `c9_decodeRegion` (a successful `decodeRegion` returns `Spec.Text.decodeArithFresh` of
   the coded bytes `[r.pos, r.stop)`) and `c9_decodeRegion_complete` (SBHUFF = 0, limits and
   code length accepted, spec succeeds ⇒ `decodeRegion` succeeds).

Hypotheses: SBREFINE = 0 and SBSYMCODELEN ≤ 63 (which `decodeRegion` checks). The refinement
path (and the Huffman path) is task 8.2.
-/

namespace JBIG2.Spec.TextEquiv

open JBIG2.MQ (Dec)
open JBIG2.Spec.IntCodeEquiv (IntCxs IntCall specCall fastCall LayoutRel call_layout
  layoutRel_init)

/-! ## Relating `Except Error` to `Option` -/

/-- `ERel R x y`: both succeed with `R`-related values, or both fail. -/
def ERel {α β : Type} (R : α → β → Prop) : Except Error α → Option β → Prop
  | .ok a, some b => R a b
  | .error _, none => True
  | _, _ => False

@[simp] private theorem eRel_ok_some {α β : Type} (R : α → β → Prop) (a : α) (b : β) :
    ERel R (.ok a) (some b) = R a b := rfl

@[simp] private theorem eRel_error_none {α β : Type} (R : α → β → Prop) (e : Error) :
    ERel R (.error e : Except Error α) (none : Option β) = True := rfl

@[simp] private theorem eRel_ok_none {α β : Type} (R : α → β → Prop) (a : α) :
    ERel R (.ok a) (none : Option β) = False := rfl

@[simp] private theorem eRel_error_some {α β : Type} (R : α → β → Prop) (e : Error)
    (b : β) :
    ERel R (.error e : Except Error α) (some b) = False := rfl

/-- `ERel` is monotone in the relation. -/
theorem ERel.mono {α β : Type} {R S : α → β → Prop} (hRS : ∀ a b, R a b → S a b) :
    ∀ {x : Except Error α} {y : Option β}, ERel R x y → ERel S x y
  | .ok a, some b, h => hRS a b h
  | .error _, none, _ => trivial
  | .ok _, none, h => h.elim
  | .error _, some _, h => h.elim

/-- Errors coincide: the fast side fails exactly when the spec side is `none`. -/
theorem ERel.error_iff {α β : Type} {R : α → β → Prop} :
    ∀ {x : Except Error α} {y : Option β}, ERel R x y → ((∃ e, x = .error e) ↔ y = none)
  | .ok _, some _, _ => by simp
  | .error e, none, _ => by simp
  | .ok _, none, h => h.elim
  | .error _, some _, h => h.elim

/-- Spec success gives fast success with a related value. -/
theorem ERel.of_some {α β : Type} {R : α → β → Prop} {x : Except Error α} {b : β}
    (h : ERel R x (some b)) : ∃ a, x = .ok a ∧ R a b := by
  cases x with
  | ok a => exact ⟨a, rfl, h⟩
  | error _ => exact h.elim

/-- Fast success gives spec success with a related value. -/
theorem ERel.of_ok {α β : Type} {R : α → β → Prop} {a : α} {y : Option β}
    (h : ERel R (.ok a) y) : ∃ b, y = some b ∧ R a b := by
  cases y with
  | some b => exact ⟨b, rfl, h⟩
  | none => exact h.elim

/-! ## Abstract back ends -/

/-- The fast back end `fs` simulates the spec back end `ss` under the state relation `R`:
integers and symbol IDs agree, the new states are related, and failures coincide. (The
refinement field is not constrained: SBREFINE = 0 never calls it.) -/
structure SourceSim {σ τ : Type} (fs : JBIG2.Text.Source σ) (ss : Spec.Text.Source τ)
    (R : σ → τ → Prop) : Prop where
  /-- Integer decoding (`none` = OOB on both sides). -/
  int : ∀ t a b, R a b → ERel (fun x y => x.1 = y.1 ∧ R x.2 y.2) (fs.int t a) (ss.int t b)
  /-- Symbol ID decoding. -/
  symbolId : ∀ a b, R a b →
    ERel (fun x y => x.1 = y.1 ∧ R x.2 y.2) (fs.symbolId a) (ss.symbolId b)

/-- The fast loop variables as the spec's (SBREG through `Bitmap.toSpec`). -/
def Loop.toSpec (st : JBIG2.Text.Loop) : Spec.Text.Loop :=
  ⟨st.region.toSpec, st.stripT, st.firstS, st.curS, st.ninstances⟩

section Sim

variable {σ τ : Type} {fs : JBIG2.Text.Source σ} {ss : Spec.Text.Source τ}
  {R : σ → τ → Prop}

/-- A required value (`Source.value`, OOB an error) is simulated. -/
theorem value_sim (hs : SourceSim fs ss R) (t : IntDecode.IAxKind) {a : σ} {b : τ}
    (h : R a b) :
    ERel (fun x y => x.1 = y.1 ∧ R x.2 y.2) (fs.value t a) (ss.value t b) := by
  have h1 := hs.int t a b h
  unfold JBIG2.Text.Source.value Spec.Text.Source.value
  revert h1
  generalize fs.int t a = A
  generalize ss.int t b = B
  rcases A with e | ⟨v, a'⟩ <;> rcases B with _ | ⟨w, b'⟩ <;> simp only [eRel_ok_some,
    eRel_error_none, eRel_ok_none, eRel_error_some, imp_self, false_implies]
  rintro ⟨rfl, hr⟩
  cases v <;> simp [hr]

/-- CURT (6.4.9) is simulated: the fast test `LOGSBSTRIPS = 0` is the spec's `SBSTRIPS = 1`. -/
theorem readCurT_sim (hs : SourceSim fs ss R) (p : JBIG2.Text.Params) {a : σ} {b : τ}
    (h : R a b) :
    ERel (fun x y => x.1 = y.1 ∧ R x.2 y.2) (JBIG2.Text.readCurT p fs a)
      (Spec.Text.readCurT p.toSpec ss b) := by
  unfold JBIG2.Text.readCurT Spec.Text.readCurT
  have he : p.toSpec.strips = 1 ↔ p.logStrips = 0 := JBIG2.Text.strips_eq_one_iff p
  by_cases hl : p.logStrips = 0
  · simp only [hl, he.mpr hl, ↓reduceIte, eRel_ok_some]
    exact ⟨trivial, h⟩
  · have hn : ¬ p.toSpec.strips = 1 := fun h' => hl (he.mp h')
    simp only [hl, hn, ↓reduceIte]
    exact value_sim hs .iait h

/-- The fast instance bitmap without refinement: the symbol, or an error for an ID out of
range. -/
theorem instanceBitmap_noRefine {p : JBIG2.Text.Params} (src : JBIG2.Text.Source σ) (id : Nat)
    (s : σ) (hr : p.refine = false) :
    JBIG2.Text.instanceBitmap p src id s =
      match p.symbols[id]? with
      | none => .error (Error.malformed .text (src.offset s) id 2)
      | some sym => .ok (sym, s) := by
  unfold JBIG2.Text.instanceBitmap
  cases p.symbols[id]? <;> simp [hr]

/-- The spec symbols are the fast symbols through `toSpec`. -/
theorem symbols_toSpec (p : JBIG2.Text.Params) (id : Nat) :
    p.toSpec.symbols[id]? = (p.symbols[id]?).map JBIG2.Bitmap.toSpec := by
  simp [JBIG2.Text.Params.toSpec, List.getElem?_map]

/-- The instance bitmap (6.4.11) without refinement is simulated. -/
theorem instanceBitmap_sim {p : JBIG2.Text.Params} (hr : p.refine = false) (id : Nat) {a : σ}
    {b : τ} (h : R a b) :
    ERel (fun x y => x.1.toSpec = y.1 ∧ R x.2 y.2) (JBIG2.Text.instanceBitmap p fs id a)
      (Spec.Text.instanceBitmap p.toSpec ss id b) := by
  rw [instanceBitmap_noRefine fs id a hr, Spec.Text.instanceBitmap_noRefine ss b hr,
    symbols_toSpec]
  cases p.symbols[id]? with
  | none => trivial
  | some sym => exact ⟨rfl, h⟩

/-- Placement (6.4.5 steps 4 c vi – xii) commutes with the abstraction (C5). -/
theorem place_toSpec (p : JBIG2.Text.Params) (st : JBIG2.Text.Loop) (ib : JBIG2.Bitmap)
    (ti : Int) :
    Loop.toSpec (JBIG2.Text.place p st ib ti) = Spec.Text.place p.toSpec (Loop.toSpec st)
      ib.toSpec ti := by
  obtain ⟨region, stripT, firstS, curS, n⟩ := st
  simp only [JBIG2.Text.place, Spec.Text.place, Loop.toSpec, JBIG2.Bitmap.toSpec_width,
    JBIG2.Bitmap.toSpec_height, JBIG2.Bitmap.c5_combine]
  rfl

/-- One instance (steps 4 c iii – xii) is simulated. -/
theorem instanceStep_sim (hs : SourceSim fs ss R) {p : JBIG2.Text.Params}
    (hr : p.refine = false) (st : JBIG2.Text.Loop) {a : σ} {b : τ} (h : R a b) :
    ERel (fun x y => Loop.toSpec x.1 = y.1 ∧ R x.2 y.2) (JBIG2.Text.instanceStep p fs st a)
      (Spec.Text.instanceStep p.toSpec ss (Loop.toSpec st) b) := by
  unfold JBIG2.Text.instanceStep Spec.Text.instanceStep
  have h1 := readCurT_sim hs p h
  revert h1
  generalize JBIG2.Text.readCurT p fs a = A
  generalize Spec.Text.readCurT p.toSpec ss b = B
  rcases A with e | ⟨curT, a1⟩ <;> rcases B with _ | ⟨curT', b1⟩ <;> simp only [eRel_ok_some,
    eRel_error_none, eRel_ok_none, eRel_error_some, imp_self, false_implies]
  rintro ⟨rfl, h1⟩
  have h2 := hs.symbolId a1 b1 h1
  revert h2
  generalize fs.symbolId a1 = A
  generalize ss.symbolId b1 = B
  rcases A with e | ⟨id, a2⟩ <;> rcases B with _ | ⟨id', b2⟩ <;> simp only [eRel_ok_some,
    eRel_error_none, eRel_ok_none, eRel_error_some, imp_self, false_implies]
  rintro ⟨rfl, h2⟩
  have h3 := instanceBitmap_sim (fs := fs) (ss := ss) hr id h2
  revert h3
  generalize JBIG2.Text.instanceBitmap p fs id a2 = A
  generalize Spec.Text.instanceBitmap p.toSpec ss id b2 = B
  rcases A with e | ⟨ib, a3⟩ <;> rcases B with _ | ⟨ib', b3⟩ <;> simp only [eRel_ok_some,
    eRel_error_none, eRel_ok_none, eRel_error_some, imp_self]
  rintro ⟨rfl, h3⟩
  exact ⟨place_toSpec p st ib _, h3⟩

/-- The start of a strip and its first instance (steps 4 b, 4 c i) is simulated. -/
theorem startStrip_sim (hs : SourceSim fs ss R) {p : JBIG2.Text.Params}
    (hr : p.refine = false) (st : JBIG2.Text.Loop) {a : σ} {b : τ} (h : R a b) :
    ERel (fun x y => Loop.toSpec x.1 = y.1 ∧ R x.2 y.2) (JBIG2.Text.startStrip p fs st a)
      (Spec.Text.startStrip p.toSpec ss (Loop.toSpec st) b) := by
  unfold JBIG2.Text.startStrip Spec.Text.startStrip
  have h1 := value_sim hs .iadt h
  revert h1
  generalize fs.value .iadt a = A
  generalize ss.value .iadt b = B
  rcases A with e | ⟨dt, a1⟩ <;> rcases B with _ | ⟨dt', b1⟩ <;> simp only [eRel_ok_some,
    eRel_error_none, eRel_ok_none, eRel_error_some, imp_self, false_implies]
  rintro ⟨rfl, h1⟩
  have h2 := value_sim hs .iafs h1
  revert h2
  generalize fs.value .iafs a1 = A
  generalize ss.value .iafs b1 = B
  rcases A with e | ⟨dfs, a2⟩ <;> rcases B with _ | ⟨dfs', b2⟩ <;> simp only [eRel_ok_some,
    eRel_error_none, eRel_ok_none, eRel_error_some, imp_self, false_implies]
  rintro ⟨rfl, h2⟩
  exact instanceStep_sim hs hr _ h2

/-- The loop after an instance (steps 4 c ii, 4 d, 4 a) is simulated, for any number of
instances still to come. -/
theorem stripLoop_sim (hs : SourceSim fs ss R) {p : JBIG2.Text.Params}
    (hr : p.refine = false) :
    ∀ (n : Nat) (st : JBIG2.Text.Loop) {a : σ} {b : τ}, R a b →
      ERel (fun x y => Loop.toSpec x.1 = y.1 ∧ R x.2 y.2) (JBIG2.Text.stripLoop p fs n st a)
        (Spec.Text.stripLoop p.toSpec ss n (Loop.toSpec st) b)
  | 0, st, a, b, h => by
    rw [JBIG2.Text.stripLoop, Spec.Text.stripLoop]
    have h1 := hs.int .iads a b h
    revert h1
    generalize fs.int .iads a = A
    generalize ss.int .iads b = B
    rcases A with e | ⟨v, a1⟩ <;> rcases B with _ | ⟨w, b1⟩ <;> simp only [eRel_ok_some,
      eRel_error_none, eRel_ok_none, eRel_error_some, imp_self, false_implies]
    rintro ⟨rfl, h1⟩
    cases v with
    | none => exact ⟨rfl, h1⟩
    | some _ => trivial
  | n + 1, st, a, b, h => by
    rw [JBIG2.Text.stripLoop, Spec.Text.stripLoop]
    have h1 := hs.int .iads a b h
    revert h1
    generalize fs.int .iads a = A
    generalize ss.int .iads b = B
    rcases A with e | ⟨v, a1⟩ <;> rcases B with _ | ⟨w, b1⟩ <;> simp only [eRel_ok_some,
      eRel_error_none, eRel_ok_none, eRel_error_some, imp_self, false_implies]
    rintro ⟨rfl, h1⟩
    cases v with
    | none =>
      simp only
      have h2 := startStrip_sim hs hr st h1
      revert h2
      generalize JBIG2.Text.startStrip p fs st a1 = A
      generalize Spec.Text.startStrip p.toSpec ss (Loop.toSpec st) b1 = B
      rcases A with e | ⟨st2, a2⟩ <;> rcases B with _ | ⟨sst2, b2⟩ <;> simp only [eRel_ok_some,
        eRel_error_none, eRel_ok_none, eRel_error_some, imp_self, false_implies]
      rintro ⟨rfl, h2⟩
      exact stripLoop_sim hs hr n st2 h2
    | some ids =>
      simp only
      have h2 := instanceStep_sim hs hr { st with curS := st.curS + ids + p.dsOffset } h1
      have e : Loop.toSpec { st with curS := st.curS + ids + p.dsOffset } =
          { Loop.toSpec st with curS := (Loop.toSpec st).curS + ids + p.toSpec.dsOffset } := rfl
      rw [e] at h2
      revert h2
      generalize JBIG2.Text.instanceStep p fs { st with curS := st.curS + ids + p.dsOffset } a1
        = A
      generalize Spec.Text.instanceStep p.toSpec ss
        { Loop.toSpec st with curS := (Loop.toSpec st).curS + ids + p.toSpec.dsOffset } b1 = B
      rcases A with e | ⟨st2, a2⟩ <;> rcases B with _ | ⟨sst2, b2⟩ <;> simp only [eRel_ok_some,
        eRel_error_none, eRel_ok_none, eRel_error_some, imp_self, false_implies]
      rintro ⟨rfl, h2⟩
      exact stripLoop_sim hs hr n st2 h2

/-- The initial variables (steps 1, 2) abstract to the spec's. -/
theorem initLoop_toSpec (p : JBIG2.Text.Params) (dt : Int) :
    Loop.toSpec (JBIG2.Text.initLoop p dt) = Spec.Text.initLoop p.toSpec dt := by
  simp only [Loop.toSpec, JBIG2.Text.initLoop, Spec.Text.initLoop, JBIG2.Bitmap.toSpec_alloc]
  rfl

/-- **The procedure (6.4.5) is simulated** over related back ends, SBREFINE = 0. -/
theorem decodeLoop_sim (hs : SourceSim fs ss R) {p : JBIG2.Text.Params}
    (hr : p.refine = false) {a : σ} {b : τ} (h : R a b) :
    ERel (fun x y => Loop.toSpec x.1 = y.1 ∧ R x.2 y.2) (JBIG2.Text.decodeLoop p fs a)
      (Spec.Text.decodeLoop p.toSpec ss b) := by
  unfold JBIG2.Text.decodeLoop Spec.Text.decodeLoop
  have h1 := value_sim hs .iadt h
  revert h1
  generalize fs.value .iadt a = A
  generalize ss.value .iadt b = B
  rcases A with e | ⟨dt, a1⟩ <;> rcases B with _ | ⟨dt', b1⟩ <;> simp only [eRel_ok_some,
    eRel_error_none, eRel_ok_none, eRel_error_some, imp_self, false_implies]
  rintro ⟨rfl, h1⟩
  have hn : p.toSpec.numInstances = p.numInstances := rfl
  rw [hn]
  cases p.numInstances with
  | zero => exact ⟨initLoop_toSpec p dt, h1⟩
  | succ n =>
    simp only
    have h2 := startStrip_sim hs hr (JBIG2.Text.initLoop p dt) h1
    rw [initLoop_toSpec] at h2
    revert h2
    generalize JBIG2.Text.startStrip p fs (JBIG2.Text.initLoop p dt) a1 = A
    generalize Spec.Text.startStrip p.toSpec ss (Spec.Text.initLoop p.toSpec dt) b1 = B
    rcases A with e | ⟨st2, a2⟩ <;> rcases B with _ | ⟨sst2, b2⟩ <;> simp only [eRel_ok_some,
      eRel_error_none, eRel_ok_none, eRel_error_some, imp_self, false_implies]
    rintro ⟨rfl, h2⟩
    exact stripLoop_sim hs hr n st2 h2

/-- The procedure returning SBREG (`decodeWith` / `Spec.Text.decode`) is simulated. -/
theorem decodeWith_sim (hs : SourceSim fs ss R) {p : JBIG2.Text.Params}
    (hr : p.refine = false) {a : σ} {b : τ} (h : R a b) :
    ERel (fun x y => x.1.toSpec = y.1 ∧ R x.2 y.2) (JBIG2.Text.decodeWith p fs a)
      (Spec.Text.decode p.toSpec ss b) := by
  unfold JBIG2.Text.decodeWith Spec.Text.decode
  have h1 := decodeLoop_sim hs hr h
  revert h1
  generalize JBIG2.Text.decodeLoop p fs a = A
  generalize Spec.Text.decodeLoop p.toSpec ss b = B
  rcases A with e | ⟨st, a1⟩ <;> rcases B with _ | ⟨sst, b1⟩ <;> simp only [eRel_ok_some,
    eRel_error_none, eRel_ok_none, eRel_error_some, imp_self, Option.map_some,
    Option.map_none]
  rintro ⟨rfl, h1⟩
  exact ⟨rfl, h1⟩

end Sim

/-! ## The arithmetic back end -/

/-- The state relation of the arithmetic back ends: C3's `LayoutRel` between the decoder and
the spec MQ state with the integer context lists (layout at base 0), and the spec refinement
contexts equal to `gr` (never touched without refinement). -/
def ArithRel (start len : Nat) (gr : Spec.MQ.Contexts) (d : Dec) (st : Spec.Text.ArithState) :
    Prop :=
  LayoutRel start len d st.mq st.ints ∧ st.gr = gr

/-- **The arithmetic back ends simulate each other** (base 0, `len ≤ 63`): `call_layout` for
every `IAx` and `IAID` call. -/
theorem arith_sim {start len : Nat} (hlen : len ≤ 63) (gr : Spec.MQ.Contexts) :
    SourceSim (JBIG2.Text.arithSource 0 len) (Spec.Text.arithSource len)
      (ArithRel start len gr) where
  int t d st h := by
    obtain ⟨e, h'⟩ := call_layout hlen h.1 (.iax t)
    simp only [JBIG2.Text.arithSource, Spec.Text.arithSource, Nat.zero_add, eRel_ok_some]
    exact ⟨e, h', h.2⟩
  symbolId d st h := by
    obtain ⟨e, h'⟩ := call_layout hlen h.1 .iaid
    simp only [JBIG2.Text.arithSource, Spec.Text.arithSource, Nat.zero_add, eRel_ok_some]
    refine ⟨?_, h', h.2⟩
    simp only [fastCall, specCall, Option.some.injEq, Int.ofNat_inj] at e
    exact e

/-! ## C9, arithmetic, SBREFINE = 0 -/

/-- **C9 (text, arithmetic, no refinement), errors included.** From a fast decoder related to
the spec MQ state and integer context lists in the standard layout (`LayoutRel`), the fast
`decodeE` and the spec `decodeArith` both succeed — with SBREG equal through `toSpec`, the
final states again related and the refinement contexts untouched — or both fail. -/
theorem c9_text_fast_rel {start : Nat} (p : JBIG2.Text.Params) (hr : p.refine = false)
    (hlen : p.symCodeLen ≤ 63) {d : Dec} {s : Spec.MQ.State} {ints : IntCxs}
    (gr : Spec.MQ.Contexts) (h : LayoutRel start p.symCodeLen d s ints) :
    ERel (fun x y => x.1.toSpec = y.1 ∧ LayoutRel start p.symCodeLen x.2 y.2.1 y.2.2.1 ∧
        y.2.2.2 = gr)
      (JBIG2.Text.decodeE p d) (Spec.Text.decodeArith p.toSpec s ints gr) := by
  unfold JBIG2.Text.decodeE Spec.Text.decodeArith
  rw [JBIG2.Text.refineContextCount_noRefine hr]
  have h1 := decodeWith_sim (arith_sim (start := start) hlen gr) hr
    (a := d) (b := (⟨s, ints, gr⟩ : Spec.Text.ArithState)) ⟨h, rfl⟩
  change ERel _ _ (Spec.Text.decode p.toSpec (Spec.Text.arithSource p.toSpec.symCodeLen)
    ⟨s, ints, gr⟩) at h1
  revert h1
  generalize JBIG2.Text.decodeWith p (JBIG2.Text.arithSource 0 p.symCodeLen) d = A
  generalize Spec.Text.decode p.toSpec (Spec.Text.arithSource p.toSpec.symCodeLen)
    ⟨s, ints, gr⟩ = B
  rcases A with e | ⟨bm, d'⟩ <;> rcases B with _ | ⟨sbm, st'⟩ <;> simp only [eRel_ok_some,
    eRel_error_none, eRel_ok_none, eRel_error_some, imp_self, Option.map_some,
    Option.map_none]
  rintro ⟨h1, h2, h3⟩
  exact ⟨h1, h2, h3⟩

/-- **C9 (text, arithmetic, no refinement): fast = spec** on SBREG, as `Option`s (both `none`
together). -/
theorem c9_text_fast_eq {start : Nat} (p : JBIG2.Text.Params) (hr : p.refine = false)
    (hlen : p.symCodeLen ≤ 63) {d : Dec} {s : Spec.MQ.State} {ints : IntCxs}
    (gr : Spec.MQ.Contexts) (h : LayoutRel start p.symCodeLen d s ints) :
    (JBIG2.Text.decode p d).map (·.1.toSpec) =
      (Spec.Text.decodeArith p.toSpec s ints gr).map (·.1) := by
  have h1 := c9_text_fast_rel p hr hlen gr h
  unfold JBIG2.Text.decode
  revert h1
  generalize JBIG2.Text.decodeE p d = A
  generalize Spec.Text.decodeArith p.toSpec s ints gr = B
  rcases A with e | ⟨bm, d'⟩ <;> rcases B with _ | ⟨sbm, st'⟩ <;> simp only [eRel_ok_some,
    eRel_error_none, eRel_ok_none, eRel_error_some, false_implies, Option.map_some,
    Option.map_none, forall_const]
  rintro ⟨h1, -⟩
  rw [h1]

/-- **C9 errors:** the fast decoder fails exactly when the specification does. -/
theorem c9_text_error_iff {start : Nat} (p : JBIG2.Text.Params) (hr : p.refine = false)
    (hlen : p.symCodeLen ≤ 63) {d : Dec} {s : Spec.MQ.State} {ints : IntCxs}
    (gr : Spec.MQ.Contexts) (h : LayoutRel start p.symCodeLen d s ints) :
    (∃ e, JBIG2.Text.decodeE p d = .error e) ↔
      Spec.Text.decodeArith p.toSpec s ints gr = none :=
  (c9_text_fast_rel p hr hlen gr h).error_iff

/-- **C9 soundness:** a fast success is a spec success with the same SBREG and related final
states. -/
theorem c9_text_fast_some {start : Nat} {p : JBIG2.Text.Params} (hr : p.refine = false)
    (hlen : p.symCodeLen ≤ 63) {d : Dec} {s : Spec.MQ.State} {ints : IntCxs}
    {gr : Spec.MQ.Contexts} (h : LayoutRel start p.symCodeLen d s ints) {b : JBIG2.Bitmap}
    {d' : Dec} (hd : JBIG2.Text.decodeE p d = .ok (b, d')) :
    ∃ s' ints', Spec.Text.decodeArith p.toSpec s ints gr = some (b.toSpec, s', ints', gr) ∧
      LayoutRel start p.symCodeLen d' s' ints' := by
  have h1 := c9_text_fast_rel p hr hlen gr h
  rw [hd] at h1
  obtain ⟨⟨sb, s', ints', gr'⟩, e, h2, h3, h4⟩ := h1.of_ok
  simp only at h2 h3 h4
  subst h2 h4
  exact ⟨s', ints', e, h3⟩

/-- **C9 completeness (rule 5):** whenever the specification decodes, the fast decoder
succeeds, with the same SBREG. -/
theorem c9_text_complete {start : Nat} {p : JBIG2.Text.Params} (hr : p.refine = false)
    (hlen : p.symCodeLen ≤ 63) {d : Dec} {s : Spec.MQ.State} {ints : IntCxs}
    {gr : Spec.MQ.Contexts} (h : LayoutRel start p.symCodeLen d s ints)
    {r : Spec.Bitmap × Spec.MQ.State × IntCxs × Spec.MQ.Contexts}
    (hs : Spec.Text.decodeArith p.toSpec s ints gr = some r) :
    ∃ b d', JBIG2.Text.decodeE p d = .ok (b, d') ∧ b.toSpec = r.1 := by
  have h1 := c9_text_fast_rel p hr hlen gr h
  rw [hs] at h1
  obtain ⟨⟨b, d'⟩, e, h2, -⟩ := h1.of_some
  exact ⟨b, d', e, h2⟩

/-! ## Segment level -/

/-- Without refinement the fresh contexts of a region are the fresh integer layout. -/
theorem freshContexts_noRefine {p : JBIG2.Text.Params} (hr : p.refine = false) :
    JBIG2.Text.freshContexts p = IntDecode.freshIntContexts p.symCodeLen := by
  unfold JBIG2.Text.freshContexts JBIG2.Text.contextsSize IntDecode.freshIntContexts
  rw [JBIG2.Text.refineContextCount_noRefine hr, Nat.zero_add]

/-- The fresh start of a region without refinement is related to the spec's fresh start on the
region's coded bytes. -/
theorem layoutRel_region {p : JBIG2.Text.Params} (hr : p.refine = false) (r : JBIG2.Reader) :
    LayoutRel r.pos p.symCodeLen (Dec.ofReader r (JBIG2.Text.freshContexts p))
      (Spec.MQ.initdec (JBIG2.Spec.MQEquiv.segment r.data r.pos r.stop))
      (IntCxs.fresh p.symCodeLen) := by
  rw [freshContexts_noRefine hr]
  exact layoutRel_init r.data r.pos r.stop p.symCodeLen

/-- The arithmetic entry of `decodeRegion` once its checks have passed. -/
private theorem decodeRegion_eq (L : Limits) (hdr : TextRegionHeader) (symbols : Array JBIG2.Bitmap)
    (len : Nat) (r : JBIG2.Reader) (hh : hdr.flags.huff = false)
    (hc : JBIG2.Text.checkRegion L hdr symbols.size r.pos = .ok ())
    (hl : JBIG2.Text.checkCodeLen L len r.pos = .ok ()) :
    JBIG2.Text.decodeRegion L hdr symbols len r =
      JBIG2.Text.decodeE (JBIG2.Text.Params.ofHeader hdr symbols len (some L))
        (Dec.ofReader r (JBIG2.Text.freshContexts
          (JBIG2.Text.Params.ofHeader hdr symbols len (some L)))) := by
  simp only [JBIG2.Text.decodeRegion, hh, hc, hl]
  rfl

/-- `decodeRegion` succeeds only after its checks. -/
private theorem decodeRegion_checks {L : Limits} {hdr : TextRegionHeader}
    {symbols : Array JBIG2.Bitmap} {len : Nat} {r : JBIG2.Reader} {x : JBIG2.Bitmap × Dec}
    (h : JBIG2.Text.decodeRegion L hdr symbols len r = .ok x) :
    hdr.flags.huff = false ∧ JBIG2.Text.checkRegion L hdr symbols.size r.pos = .ok () ∧
      JBIG2.Text.checkCodeLen L len r.pos = .ok () := by
  unfold JBIG2.Text.decodeRegion at h
  cases hh : hdr.flags.huff
  · simp only [hh] at h
    cases hc : JBIG2.Text.checkRegion L hdr symbols.size r.pos with
    | error e => rw [hc] at h; cases h
    | ok u =>
      cases hl : JBIG2.Text.checkCodeLen L len r.pos with
      | error e => rw [hc, hl] at h; cases h
      | ok v => exact ⟨rfl, rfl, rfl⟩
  · simp only [hh] at h
    cases h

/-- **C9 at the segment level (arithmetic, SBREFINE = 0).** A successful `decodeRegion`
returns the specification's `decodeArithFresh` of the region's coded bytes `[r.pos, r.stop)`
(with the header's parameters on the abstracted symbols). -/
theorem c9_decodeRegion (L : Limits) (hdr : TextRegionHeader) (symbols : Array JBIG2.Bitmap)
    (len : Nat) (r : JBIG2.Reader) (hr : hdr.flags.refine = false) {b : JBIG2.Bitmap} {d' : Dec}
    (h : JBIG2.Text.decodeRegion L hdr symbols len r = .ok (b, d')) :
    Spec.Text.decodeArithFresh
        (Spec.Text.Params.ofHeader hdr (symbols.toList.map JBIG2.Bitmap.toSpec) len) (JBIG2.Spec.MQEquiv.segment r.data r.pos r.stop) = some b.toSpec := by
  obtain ⟨hh, hc, hl⟩ := decodeRegion_checks h
  have hlen : len ≤ 63 := ((JBIG2.Text.checkCodeLen_ok_iff L len r.pos).mp hl).1
  rw [decodeRegion_eq L hdr symbols len r hh hc hl] at h
  have h1 := c9_text_fast_some (p := JBIG2.Text.Params.ofHeader hdr symbols len (some L))
    (gr := Spec.MQ.freshContexts 0) hr hlen (layoutRel_region hr r) h
  obtain ⟨s', ints', e, -⟩ := h1
  unfold Spec.Text.decodeArithFresh
  have hcount : Spec.Text.refineContextCount
      (Spec.Text.Params.ofHeader hdr (symbols.toList.map JBIG2.Bitmap.toSpec) len) = 0 := by
    simp [Spec.Text.refineContextCount, Spec.Text.Params.ofHeader, hr]
  rw [hcount]
  have e' : Spec.Text.decodeArith
      (Spec.Text.Params.ofHeader hdr (symbols.toList.map JBIG2.Bitmap.toSpec) len)
      (Spec.MQ.initdec (JBIG2.Spec.MQEquiv.segment r.data r.pos r.stop))
      (IntCxs.fresh len) (Spec.MQ.freshContexts 0) =
        some (b.toSpec, s', ints', Spec.MQ.freshContexts 0) := e
  exact (congrArg (Option.map (·.1)) e' :)

/-- **C9 completeness at the segment level (rule 5).** With SBHUFF = 0, SBREFINE = 0 and the
region's limits and code length accepted, `decodeRegion` succeeds whenever the specification
decodes the region's coded bytes. -/
theorem c9_decodeRegion_complete (L : Limits) (hdr : TextRegionHeader)
    (symbols : Array JBIG2.Bitmap) (len : Nat) (r : JBIG2.Reader) (hh : hdr.flags.huff = false)
    (hr : hdr.flags.refine = false)
    (hc : JBIG2.Text.checkRegion L hdr symbols.size r.pos = .ok ())
    (hl : JBIG2.Text.checkCodeLen L len r.pos = .ok ())
    (hs : (Spec.Text.decodeArithFresh
        (Spec.Text.Params.ofHeader hdr (symbols.toList.map JBIG2.Bitmap.toSpec) len)
        (JBIG2.Spec.MQEquiv.segment r.data r.pos r.stop)).isSome) :
    ∃ b d', JBIG2.Text.decodeRegion L hdr symbols len r = .ok (b, d') := by
  have hlen : len ≤ 63 := ((JBIG2.Text.checkCodeLen_ok_iff L len r.pos).mp hl).1
  rw [decodeRegion_eq L hdr symbols len r hh hc hl]
  have hcount : Spec.Text.refineContextCount
      (Spec.Text.Params.ofHeader hdr (symbols.toList.map JBIG2.Bitmap.toSpec) len) = 0 := by
    simp [Spec.Text.refineContextCount, Spec.Text.Params.ofHeader, hr]
  have h1 : ERel _ (JBIG2.Text.decodeE _ _) (Spec.Text.decodeArith
      (Spec.Text.Params.ofHeader hdr (symbols.toList.map JBIG2.Bitmap.toSpec) len)
      (Spec.MQ.initdec (JBIG2.Spec.MQEquiv.segment r.data r.pos r.stop))
      (IntCxs.fresh len) (Spec.MQ.freshContexts 0)) :=
    c9_text_fast_rel (JBIG2.Text.Params.ofHeader hdr symbols len (some L)) hr hlen
      (Spec.MQ.freshContexts 0) (layoutRel_region hr r)
  unfold Spec.Text.decodeArithFresh at hs
  rw [hcount] at hs
  change (Option.map _ (Spec.Text.decodeArith _ _ (IntCxs.fresh len) _)).isSome = true at hs
  cases hB : Spec.Text.decodeArith
      (Spec.Text.Params.ofHeader hdr (symbols.toList.map JBIG2.Bitmap.toSpec) len)
      (Spec.MQ.initdec (JBIG2.Spec.MQEquiv.segment r.data r.pos r.stop))
      (IntCxs.fresh len) (Spec.MQ.freshContexts 0) with
  | none => rw [hB] at hs; simp at hs
  | some y =>
    rw [hB] at h1
    obtain ⟨⟨b, d'⟩, e, -⟩ := h1.of_some
    exact ⟨b, d', e⟩

end JBIG2.Spec.TextEquiv
