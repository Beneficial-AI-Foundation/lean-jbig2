import JBIG2Spec.SymbolDictEquiv
import JBIG2Spec.TextEquiv.Refinement

/-!
# C9 dictionary symbol bitmaps (Plan.md §§4–5, T.88 6.5.8, Tables 17 and 18)

Two checks occur at different levels. The dictionary checks REFAGGNINST only
for an aggregate. Its text decoder separately checks the dimensions of each
refined instance. The former guard wraps the specification source, while the
latter belongs to the arithmetic or Huffman text source inside the aggregate.
The outer state relation can therefore retain dictionary contexts across a
nested text call whose own state has a different layout.
-/

namespace JBIG2.Spec.SymbolDictEquiv.Symbol

open TextEquiv (ERel)

variable {σ τ : Type} {fs : JBIG2.SymbolDict.Source σ} {ss : SymbolDict.Source τ}
  {R : σ → τ → Prop} {p : JBIG2.SymbolDict.Params}

/-- Independent guard on the count in a Table 17 call. -/
def instancesFit (limits : Option Limits) (n : Nat) : Bool :=
  match limits with
  | none => true
  | some L => decide (n ≤ L.maxTextInstances)

/-- Correspondence of the count check, independent of the error offset. -/
theorem checkInstances_ok_iff (p : JBIG2.SymbolDict.Params) (n off : Nat) :
    JBIG2.SymbolDict.checkInstances p n off = .ok () ↔ instancesFit p.limits n = true := by
  unfold JBIG2.SymbolDict.checkInstances instancesFit
  cases p.limits <;> simp [Limits.check_ok_iff, Limits.get]

/-- Guard the aggregate call in the original symbol and class procedures.
The supplied source handles any limits *inside* that call. -/
def checked (limits : Option Limits) (src : SymbolDict.Source τ) : SymbolDict.Source τ :=
  { src with aggregate := fun tp s =>
      if instancesFit limits tp.numInstances then src.aggregate tp s else none }

/-- The aggregate guard vanishes for an unlimited dictionary. -/
theorem checked_none (src : SymbolDict.Source τ) : checked none src = src := by
  simp [checked, instancesFit]

/-- Check the refinement dimensions inside the spec text decoder. -/
def nested (limits : Option Limits) (src : Text.Source τ) : Text.Source τ :=
  { src with refine := fun rp s =>
      if TextEquiv.Refinement.fits limits rp.width rp.height then src.refine rp s else none }

/-- The nested source is precisely the one used by the text simulation. -/
theorem nested_eq (tp : JBIG2.Text.Params) (src : Text.Source τ) :
    nested tp.refineLimits src = TextEquiv.Refinement.checked tp src := rfl

/-- Arithmetic dictionary source with checked text refinements. The generic
contexts stay in the dictionary while MQ, integer and refinement contexts
travel through the nested text procedure. -/
def arithSource (limits : Option Limits) (sp : SymbolDict.Params) :
    SymbolDict.Source SymbolDict.ArithState :=
  { SymbolDict.arithSource sp with aggregate := fun tp st =>
      (Text.decode tp (nested limits (Text.arithSource tp.symCodeLen))
        ⟨st.mq, st.ints, st.gr⟩).map fun r =>
          (r.1, { st with mq := r.2.mq, ints := r.2.ints, gr := r.2.gr }) }

/-- Huffman dictionary source with checked text refinements. The dictionary
and its aggregate share the bit suffix and GR_stats. -/
def huffSource (limits : Option Limits) (sp : SymbolDict.Params) (tb : SymbolDict.HuffTables) :
    SymbolDict.Source Text.HuffState :=
  { SymbolDict.huffSource sp tb with
    aggregate := fun tp =>
      Text.decode tp (nested limits (Text.huffSource tp (SymbolDict.aggTables sp))) }

/-- With no refinement limits the arithmetic source is the original spec. -/
theorem arithSource_none (sp : SymbolDict.Params) :
    arithSource none sp = SymbolDict.arithSource sp := by
  simp [arithSource, nested, TextEquiv.Refinement.fits, SymbolDict.arithSource, Text.decodeArith,
    Option.map_map, Function.comp_def]

/-- With no refinement limits the Huffman source is the original spec. -/
theorem huffSource_none (sp : SymbolDict.Params) (tb : SymbolDict.HuffTables) :
    huffSource none sp tb = SymbolDict.huffSource sp tb := by
  simp [huffSource, nested, TextEquiv.Refinement.fits, SymbolDict.huffSource]

/-- Table 17 preserves the dictionary code length and all prior symbols. -/
theorem aggParams_toSpec (p : JBIG2.SymbolDict.Params) (w h n : Nat)
    (syms : Array JBIG2.Bitmap) :
    (JBIG2.SymbolDict.aggParams p w h n syms).toSpec =
      SymbolDict.aggParams p.toSpec w h n (syms.toList.map JBIG2.Bitmap.toSpec) := by
  simp [JBIG2.SymbolDict.aggParams, JBIG2.Text.Params.toSpec, SymbolDict.aggParams,
    JBIG2.SymbolDict.Params.codeLen_toSpec]
  exact ⟨rfl, rfl⟩

/-- Extend integer and direct decoding with the calls made in refinement mode.
Only the actual dictionary template, code length, limits and reachable counts
are required, allowing a source with a dictionary-specific context layout. -/
structure SourceSim (p : JBIG2.SymbolDict.Params) (fs : JBIG2.SymbolDict.Source σ)
    (ss : SymbolDict.Source τ) (R : σ → τ → Prop) : Prop
    extends SymbolDictEquiv.SourceSim fs ss R where
  symbolId : p.refAgg = true → ∀ a b, R a b →
    ERel (fun x y => x.1 = y.1 ∧ R x.2 y.2) (fs.symbolId a) (ss.symbolId b)
  refine : p.refAgg = true → ∀ w h ref dx dy a b, R a b →
    ERel (fun x y => x.1.toSpec = y.1 ∧ R x.2 y.2)
      (fs.refine (JBIG2.SymbolDict.refineParams p w h ref dx dy) a)
      (ss.refine (JBIG2.SymbolDict.refineParams p w h ref dx dy).toSpec b)
  aggregate : p.refAgg = true → ∀ w h n syms a b, 1 < n → instancesFit p.limits n = true →
    R a b → ERel (fun x y => x.1.toSpec = y.1 ∧ R x.2 y.2)
      (fs.aggregate (JBIG2.SymbolDict.aggParams p w h n syms) a)
      (ss.aggregate (JBIG2.SymbolDict.aggParams p w h n syms).toSpec b)

/-- The count guard leaves integer and direct operations unchanged, so class
and export loops can still use the original source lemmas. -/
theorem SourceSim.checked_base (hs : SourceSim p fs ss R) :
    SymbolDictEquiv.SourceSim fs (checked p.limits ss) R :=
  ⟨hs.int, hs.direct⟩

private theorem step {α : Type} {x : Except Error (α × σ)} {y : Option (α × τ)}
    (h : ERel (fun u v => u.1 = v.1 ∧ R u.2 v.2) x y) :
    (∃ e, x = .error e ∧ y = none) ∨
      ∃ v a b, x = .ok (v, a) ∧ y = some (v, b) ∧ R a b := by
  rcases x with e | ⟨v, a⟩ <;> rcases y with _ | ⟨w, b⟩
  · exact .inl ⟨e, rfl, rfl⟩
  · exact h.elim
  · exact h.elim
  · exact .inr ⟨v, a, b, rfl, by rw [show v = w from h.1], h.2⟩

/-- One refinement (Table 18), including OOB offsets and out-of-range IDs. -/
theorem refineOne_sim (hs : SourceSim p fs ss R) (hr : p.refAgg = true) (w h : Nat)
    (syms : Array JBIG2.Bitmap) {a : σ} {b : τ} (hab : R a b) :
    ERel (fun x y => x.1.toSpec = y.1 ∧ R x.2 y.2)
      (JBIG2.SymbolDict.refineOne p fs w h syms a)
      (SymbolDict.refineOne p.toSpec ss w h (syms.toList.map JBIG2.Bitmap.toSpec) b) := by
  unfold JBIG2.SymbolDict.refineOne SymbolDict.refineOne
  rcases step (hs.symbolId hr a b hab) with ⟨e, x, y⟩ | ⟨id, a₁, b₁, x, y, h₁⟩
  · rw [x, y]; trivial
  rw [x, y]
  rcases step (value_sim hs.toSourceSim .iardx h₁) with ⟨e, x, y⟩ | ⟨dx, a₂, b₂, x, y, h₂⟩
  · simp only [x, y, ERel]
  simp only [x, y]
  rcases step (value_sim hs.toSourceSim .iardy h₂) with ⟨e, x, y⟩ | ⟨dy, a₃, b₃, x, y, h₃⟩
  · simp only [x, y, ERel]
  simp only [x, y, List.getElem?_map, Array.getElem?_toList]
  cases syms[id]? with
  | none => trivial
  | some ref => exact hs.refine hr w h ref dx dy a₃ b₃ h₃

/-- The count guard applies only to aggregates. Single refinements use the
same simulation with either dictionary source. -/
theorem refineOne_checked (hs : SourceSim p fs ss R) (hr : p.refAgg = true) (w h : Nat)
    (syms : Array JBIG2.Bitmap) {a : σ} {b : τ} (hab : R a b) :
    ERel (fun x y => x.1.toSpec = y.1 ∧ R x.2 y.2)
      (JBIG2.SymbolDict.refineOne p fs w h syms a)
      (SymbolDict.refineOne p.toSpec (checked p.limits ss) w h
        (syms.toList.map JBIG2.Bitmap.toSpec) b) :=
  refineOne_sim hs hr w h syms hab

/-- Every 6.5.8 branch, with the independent count guard in the specification.
The symbol array consists of input symbols followed by all symbols decoded so far. -/
theorem symbolBitmap_sim (hs : SourceSim p fs ss R) (w h : Nat) (syms : Array JBIG2.Bitmap)
    {a : σ} {b : τ} (hab : R a b) :
    ERel (fun x y => x.1.toSpec = y.1 ∧ R x.2 y.2)
      (JBIG2.SymbolDict.symbolBitmap p fs w h syms a)
      (SymbolDict.symbolBitmap p.toSpec (checked p.limits ss) w h
        (syms.toList.map JBIG2.Bitmap.toSpec) b) := by
  unfold JBIG2.SymbolDict.symbolBitmap SymbolDict.symbolBitmap
  rw [show p.toSpec.refAgg = p.refAgg from rfl]
  cases hr : p.refAgg with
  | false => exact hs.direct w h a b hab
  | true =>
    have ev : (checked p.limits ss).value = ss.value := rfl
    rcases step (value_sim hs.toSourceSim .iaai hab) with ⟨e, x, y⟩ | ⟨n, a', b', x, y, h'⟩
    · simp only [ev, x, y, ↓reduceIte, ERel]
    simp only [ev, x, y, ↓reduceIte]
    by_cases hn : n ≤ 0
    · simp only [hn, ↓reduceIte, ERel]
    by_cases ho : n = 1
    · simp only [ho, ↓reduceIte]
      exact refineOne_checked hs hr w h syms h'
    simp only [hn, ho, ↓reduceIte, ← aggParams_toSpec]
    have count : (JBIG2.SymbolDict.aggParams p w h n.toNat syms).toSpec.numInstances =
        n.toNat := rfl
    cases hc : JBIG2.SymbolDict.checkInstances p n.toNat (fs.offset a') with
    | error e =>
      have bad : ¬ instancesFit p.limits n.toNat = true := by
        rw [← checkInstances_ok_iff p n.toNat (fs.offset a'), hc]
        simp
      simp only [checked, count, bad, Bool.false_eq_true, ↓reduceIte, ERel]
    | ok u =>
      cases u
      have good := (checkInstances_ok_iff _ _ _).mp hc
      simp only [checked, count, good, ↓reduceIte]
      exact hs.aggregate hr w h n.toNat syms a' b' (by omega) good h'

/-- With no limits the same simulation targets the unmodified dictionary procedure. -/
theorem symbolBitmap_noLimits (hs : SourceSim p fs ss R) (hl : p.limits = none)
    (w h : Nat) (syms : Array JBIG2.Bitmap) {a : σ} {b : τ} (hab : R a b) :
    ERel (fun x y => x.1.toSpec = y.1 ∧ R x.2 y.2)
      (JBIG2.SymbolDict.symbolBitmap p fs w h syms a)
      (SymbolDict.symbolBitmap p.toSpec ss w h (syms.toList.map JBIG2.Bitmap.toSpec) b) := by
  simpa only [hl, checked_none] using symbolBitmap_sim hs w h syms hab

end JBIG2.Spec.SymbolDictEquiv.Symbol
