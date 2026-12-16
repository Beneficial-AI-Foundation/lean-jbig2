import JBIG2Spec.SymbolDictEquiv.Symbol
import JBIG2Spec.SymbolDictEquiv.Columns
import JBIG2Spec.TextEquiv.Arithmetic

/-!
# C9 arithmetic dictionary source with refinement and aggregation

Plan.md §§4–5, T.88 (08/2018) 6.5.8, Tables 17 and 18, 6.4 and Annex A.
Dictionary integers, single refinements and nested text calls use one shared
arithmetic stream. GB_stats lives separately. Only direct symbols swap it into
the decoder, and all other calls preserve it while updating the shared layout.
-/

namespace JBIG2.Spec.SymbolDictEquiv.Arithmetic

open JBIG2.MQ (Dec)
open MQEquiv (CxRel segment freshContexts_rel)
open IntCodeEquiv (IntCxs)
open TextEquiv (ERel)
open TextEquiv.Arithmetic (Layout layout_init integer_sim refine_sim c9_text_checked)

/-- The dictionary's shared arithmetic layout plus its separate generic contexts. -/
def ArithRel (start : Nat) (p : JBIG2.SymbolDict.Params)
    (a : JBIG2.SymbolDict.ArithState) (b : SymbolDict.ArithState) : Prop :=
  Layout start (JBIG2.SymbolDict.refineContextCount p) p.codeLen a.d ⟨b.mq, b.ints, b.gr⟩ ∧
    CxRel a.gb b.gb

/-- INITDEC with fresh integer, generic and refinement contexts, for either
value of SDREFAGG. -/
theorem fresh_rel (p : JBIG2.SymbolDict.Params) (r : Reader) :
    ArithRel r.pos p
      ⟨Dec.ofReader r (JBIG2.SymbolDict.freshContexts p), JBIG2.SymbolDict.freshGeneric p⟩
      ⟨MQ.initdec (segment r.data r.pos r.stop), IntCxs.fresh p.toSpec.codeLen,
        MQ.freshContexts (SymbolDict.genericContextCount p.toSpec),
        MQ.freshContexts (SymbolDict.refineContextCount p.toSpec)⟩ := by
  rw [JBIG2.SymbolDict.Params.codeLen_toSpec]
  exact ⟨layout_init r.data r.pos r.stop _ _, freshContexts_rel _⟩

variable {start : Nat} {p : JBIG2.SymbolDict.Params} {a : JBIG2.SymbolDict.ArithState}
  {b : SymbolDict.ArithState}

private theorem direct_sim (w h : Nat) (hab : ArithRel start p a b) :
    ERel (fun x y => x.1.toSpec = y.1 ∧ ArithRel start p x.2 y.2)
      ((JBIG2.SymbolDict.arithSource p).direct w h a)
      ((Symbol.arithSource p.limits p.toSpec).direct w h b) := by
  obtain ⟨d, gb⟩ := a
  obtain ⟨hl, hg⟩ := hab
  have hr := GenericEquiv.c6_generic_fast_rel (JBIG2.SymbolDict.genericParams p w h)
    (rel_swapIn hl.regs hg)
  have hp : (JBIG2.SymbolDict.genericParams p w h).toSpec =
      SymbolDict.genericParams p.toSpec w h := rfl
  rw [hp] at hr
  simp only [Symbol.arithSource, JBIG2.SymbolDict.arithSource, SymbolDict.arithSource]
  simp only at hr
  generalize JBIG2.Generic.decode (JBIG2.SymbolDict.genericParams p w h) { d with cx := gb } =
    X at hr ⊢
  generalize Generic.decode (SymbolDict.genericParams p.toSpec w h) b.mq b.gb = Y at hr ⊢
  cases hr with
  | none => trivial
  | @some x y hxy =>
    obtain ⟨bm, d'⟩ := x
    exact ⟨hxy.1, ⟨regs_swapOut hxy.2 d.cx, hl.grLen, hl.gr, hl.iaxLen, hl.iax,
      hl.iaidLen, hl.iaid⟩, hxy.2.cx⟩

/-- Table 18 uses the same template and adaptive pixels as a Table 17
instance. The capacity bound holds even for invalid parameters. -/
theorem contextCount_le (hr : p.refAgg = true) (w h : Nat) (ref : JBIG2.Bitmap) (dx dy : Int) :
    Refine.contextCount (JBIG2.SymbolDict.refineParams p w h ref dx dy).toSpec ≤
      JBIG2.SymbolDict.refineContextCount p := by
  rw [← JBIG2.SymbolDict.aggParams_refineContextCount hr w h 1 #[]]
  exact TextEquiv.Arithmetic.contextCount_le (JBIG2.SymbolDict.aggParams p w h 1 #[])
    rfl ref 0 0 dx dy

private theorem single_sim (hr : p.refAgg = true) (w h : Nat) (ref : JBIG2.Bitmap)
    (dx dy : Int) (hab : ArithRel start p a b) :
    let rp := JBIG2.SymbolDict.refineParams p w h ref dx dy
    ERel (fun x y => x.1.toSpec = y.1 ∧ ArithRel start p x.2 y.2)
      ((JBIG2.SymbolDict.arithSource p).refine rp a)
      ((Symbol.arithSource p.limits p.toSpec).refine rp.toSpec b) := by
  intro rp
  have he := refine_sim rp (contextCount_le hr w h ref dx dy) hab.1
  simp only [Symbol.arithSource, JBIG2.SymbolDict.arithSource, SymbolDict.arithSource,
    JBIG2.Text.arithSource, Text.arithSource] at he ⊢
  generalize JBIG2.Refine.decode rp a.d = X at he ⊢
  generalize Refine.decode rp.toSpec b.mq b.gr = Y at he ⊢
  rcases X with _ | ⟨bm, d'⟩ <;> rcases Y with _ | ⟨sbm, s', gr'⟩
  · trivial
  · exact False.elim he
  · exact False.elim he
  · exact ⟨he.1, he.2, hab.2⟩

private theorem aggregate_sim (hr : p.refAgg = true) (hlen : p.codeLen ≤ 63)
    (w h n : Nat) (syms : Array JBIG2.Bitmap) (hab : ArithRel start p a b) :
    let tp := JBIG2.SymbolDict.aggParams p w h n syms
    ERel (fun x y => x.1.toSpec = y.1 ∧ ArithRel start p x.2 y.2)
      ((JBIG2.SymbolDict.arithSource p).aggregate tp a)
      ((Symbol.arithSource p.limits p.toSpec).aggregate tp.toSpec b) := by
  intro tp
  have hc : JBIG2.Text.refineContextCount tp = JBIG2.SymbolDict.refineContextCount p :=
    JBIG2.SymbolDict.aggParams_refineContextCount hr w h n syms
  have hl := hab.1
  rw [← hc] at hl
  have he := c9_text_checked (p := tp) hlen hl
  rw [hc] at he
  have hsrc : TextEquiv.Refinement.checked tp (Text.arithSource tp.symCodeLen) =
      Symbol.nested p.limits (Text.arithSource tp.toSpec.symCodeLen) := rfl
  rw [hsrc] at he
  simp only [JBIG2.SymbolDict.arithSource, Symbol.arithSource]
  generalize JBIG2.Text.decodeE tp a.d = X at he ⊢
  generalize Text.decode tp.toSpec (Symbol.nested p.limits (Text.arithSource tp.toSpec.symCodeLen))
    ⟨b.mq, b.ints, b.gr⟩ = Y at he ⊢
  rcases X with e | ⟨bm, d'⟩ <;> rcases Y with _ | ⟨sbm, st'⟩
  · trivial
  · exact False.elim he
  · exact False.elim he
  · exact ⟨he.1, he.2, hab.2⟩

/-- The full arithmetic dictionary source simulation. The count guard is
applied by `Symbol.checked` in the outer procedure. Inside an aggregate the
dictionary limits guard each refined instance. -/
theorem arith_sim (start : Nat) (p : JBIG2.SymbolDict.Params) (hlen : p.codeLen ≤ 63) :
    Symbol.SourceSim p (JBIG2.SymbolDict.arithSource p)
      (Symbol.arithSource p.limits p.toSpec) (ArithRel start p) where
  int t a b h := by
    have he := (integer_sim start _ _ hlen).int t _ _ h.1
    simp only [JBIG2.Text.arithSource, Text.arithSource, ERel] at he
    simp only [JBIG2.SymbolDict.arithSource, Symbol.arithSource, SymbolDict.arithSource,
      JBIG2.SymbolDict.Params.codeLen_toSpec, ERel]
    exact ⟨he.1, he.2, h.2⟩
  direct w h _ _ hab := direct_sim w h hab
  symbolId _ a b h := by
    have he := (integer_sim start _ _ hlen).symbolId _ _ h.1
    simp only [JBIG2.Text.arithSource, Text.arithSource, ERel] at he
    simp only [JBIG2.SymbolDict.arithSource, Symbol.arithSource, SymbolDict.arithSource,
      JBIG2.SymbolDict.Params.codeLen_toSpec, ERel]
    exact ⟨he.1, he.2, h.2⟩
  refine hr w h ref dx dy _ _ hab := single_sim hr w h ref dx dy hab
  aggregate hr w h n syms _ _ _ _ hab := aggregate_sim hr hlen w h n syms hab

/-- Collective bitmaps are unavailable in arithmetic coding. Both sources
reject the operation, including under the aggregate count guard. -/
theorem collective_sim (start : Nat) (p : JBIG2.SymbolDict.Params) :
    Columns.CollectiveSim p.limits (JBIG2.SymbolDict.arithSource p)
      (Symbol.arithSource p.limits p.toSpec) (ArithRel start p) :=
  fun _ _ _ _ _ _ => trivial

/-- The only code length hypothesis of the source simulation follows from
the region's existing dictionary checks. -/
theorem region_sim {L : Limits} {hdr : SymbolDictHeader} {inputs : Array JBIG2.Bitmap}
    {r : Reader} (hc : JBIG2.SymbolDict.checkDict L hdr inputs.size r.pos = .ok ()) :
    let params := JBIG2.SymbolDict.Params.ofHeader hdr inputs (some L)
    Symbol.SourceSim params (JBIG2.SymbolDict.arithSource params)
      (Symbol.arithSource (some L) params.toSpec) (ArithRel r.pos params) :=
  arith_sim _ _ (checkDict_codeLen hc)

/-- Table 17, Table 18 and direct decoding against the original specification
when size and instance limits are disabled. -/
theorem symbolBitmap_noLimits (hl : p.limits = none) (hlen : p.codeLen ≤ 63)
    (w h : Nat) (syms : Array JBIG2.Bitmap) (hab : ArithRel start p a b) :
    ERel (fun x y => x.1.toSpec = y.1 ∧ ArithRel start p x.2 y.2)
      (JBIG2.SymbolDict.symbolBitmap p (JBIG2.SymbolDict.arithSource p) w h syms a)
      (SymbolDict.symbolBitmap p.toSpec (SymbolDict.arithSource p.toSpec) w h
        (syms.toList.map JBIG2.Bitmap.toSpec) b) := by
  have hs := arith_sim start p hlen
  rw [hl, Symbol.arithSource_none] at hs
  exact Symbol.symbolBitmap_noLimits hs hl w h syms hab

end JBIG2.Spec.SymbolDictEquiv.Arithmetic
