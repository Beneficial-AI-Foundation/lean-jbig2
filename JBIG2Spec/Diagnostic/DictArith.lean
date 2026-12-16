import JBIG2Spec.Diagnostic.Height
import JBIG2Spec.Diagnostic.TextArith
import JBIG2Spec.Decode.Contexts

/-!
# Arithmetic symbol dictionaries with exact diagnostics

Plan.md §§4–5 (C9, C11), T.88 (08/2018) 6.5.8, Tables 17 and 18, 7.4.2
and Annexes A and E. Direct symbols use GB_stats while refinements and
aggregates share GR_stats. The specification retains both lists across
segment boundaries and tracks absolute offsets throughout the MQ stream.
-/

namespace JBIG2.Spec.Diagnostic.DictArith

open JBIG2.MQ (Dec)
open MQEquiv (CxRel segment freshContexts_rel)
open IntCodeEquiv (specCall IntCxs cxOf)
open SymbolDictEquiv (rel_swapIn regs_swapOut checkDict_codeLen)
open SymbolDictEquiv.Arithmetic (ArithRel contextCount_le)
open TextEquiv.Arithmetic (integer_sim refine_sim)

/-- Arithmetic source with separate context lists, sharing the integer and
refinement lists with nested text regions. -/
def source (start : Nat) (limits : Option Limits) (p : SymbolDict.Params) :
    Dict.Source SymbolDict.ArithState where
  int t st :=
    let r := specCall p.codeLen st.mq st.ints (.iax t)
    .ok (r.1, { st with mq := r.2.1, ints := r.2.2 })
  symbolId st :=
    let r := IntCode.decodeIAID p.codeLen st.mq st.ints.iaid
    .ok (r.1, { st with mq := r.2.1, ints := { st.ints with iaid := r.2.2 } })
  direct w h st :=
    match Generic.decode (SymbolDict.genericParams p w h) st.mq st.gb with
    | none => .error (Error.malformed .symbolDict (start + st.mq.pos) p.template 11)
    | some (bm, mq, gb) => .ok (bm, { st with mq, gb })
  refine rp st :=
    match Refine.decode rp st.mq st.gr with
    | none => .error (Error.malformed .symbolDict (start + st.mq.pos) rp.grTemplate 12)
    | some (bm, mq, gr) => .ok (bm, { st with mq, gr })
  aggregate tp st :=
    (TextArith.decode start tp limits ⟨st.mq, st.ints, st.gr⟩).map fun x =>
      (x.1, { st with mq := x.2.mq, ints := x.2.ints, gr := x.2.gr })
  collective _ _ st := .error (Error.malformed .symbolDict (start + st.mq.pos) 15 13)
  offset st := start + st.mq.pos

variable {start : Nat} {p : JBIG2.SymbolDict.Params} {a : JBIG2.SymbolDict.ArithState}
  {b : SymbolDict.ArithState}

private theorem direct_sim (w h : Nat) (hab : ArithRel start p a b) :
    Rel (fun x y => x.1.toSpec = y.1 ∧ ArithRel start p x.2 y.2)
      ((JBIG2.SymbolDict.arithSource p).direct w h a)
      ((source start p.limits p.toSpec).direct w h b) := by
  obtain ⟨d, gb⟩ := a
  obtain ⟨hl, hg⟩ := hab
  have hr := GenericEquiv.c6_generic_fast_rel (JBIG2.SymbolDict.genericParams p w h)
    (rel_swapIn hl.regs hg)
  rw [show (JBIG2.SymbolDict.genericParams p w h).toSpec =
      SymbolDict.genericParams p.toSpec w h from rfl] at hr
  simp only [source, JBIG2.SymbolDict.arithSource]
  simp only at hr
  generalize JBIG2.Generic.decode (JBIG2.SymbolDict.genericParams p w h) { d with cx := gb } =
    X at hr ⊢
  generalize Generic.decode (SymbolDict.genericParams p.toSpec w h) b.mq b.gb = Y at hr ⊢
  cases hr with
  | none =>
    rw [show d.pos = start + b.mq.pos from hl.regs.sim.pos]
    exact Eq.refl _
  | @some x y hxy =>
    obtain ⟨bm, d'⟩ := x
    exact ⟨hxy.1, ⟨regs_swapOut hxy.2 d.cx, hl.grLen, hl.gr, hl.iaxLen, hl.iax,
      hl.iaidLen, hl.iaid⟩, hxy.2.cx⟩

private theorem single_sim (hr : p.refAgg = true) (w h : Nat) (ref : JBIG2.Bitmap)
    (dx dy : Int) (hab : ArithRel start p a b) :
    let rp := JBIG2.SymbolDict.refineParams p w h ref dx dy
    Rel (fun x y => x.1.toSpec = y.1 ∧ ArithRel start p x.2 y.2)
      ((JBIG2.SymbolDict.arithSource p).refine rp a)
      ((source start p.limits p.toSpec).refine rp.toSpec b) := by
  intro rp
  have he := refine_sim rp (contextCount_le hr w h ref dx dy) hab.1
  simp only [source, JBIG2.SymbolDict.arithSource, JBIG2.Text.arithSource,
    Spec.Text.arithSource] at he ⊢
  generalize JBIG2.Refine.decode rp a.d = X at he ⊢
  generalize Refine.decode rp.toSpec b.mq b.gr = Y at he ⊢
  rcases X with _ | ⟨bm, d'⟩ <;> rcases Y with _ | ⟨sbm, s', gr'⟩
  · rw [hab.1.regs.sim.pos]
    exact Eq.refl _
  · exact False.elim he
  · exact False.elim he
  · exact ⟨he.1, he.2, hab.2⟩

private theorem aggregate_sim (hr : p.refAgg = true) (hlen : p.codeLen ≤ 63)
    (w h n : Nat) (syms : Array JBIG2.Bitmap) (hab : ArithRel start p a b) :
    let tp := JBIG2.SymbolDict.aggParams p w h n syms
    Rel (fun x y => x.1.toSpec = y.1 ∧ ArithRel start p x.2 y.2)
      ((JBIG2.SymbolDict.arithSource p).aggregate tp a)
      ((source start p.limits p.toSpec).aggregate tp.toSpec b) := by
  intro tp
  have hc : JBIG2.Text.refineContextCount tp = JBIG2.SymbolDict.refineContextCount p :=
    JBIG2.SymbolDict.aggParams_refineContextCount hr w h n syms
  have hl := hab.1
  rw [← hc] at hl
  have he := TextArith.decode_sim (p := tp) hlen hl
  rw [hc, show tp.refineLimits = p.limits from rfl] at he
  simp only [JBIG2.SymbolDict.arithSource, source]
  rcases Dict.step he with ⟨e, x, y⟩ | ⟨⟨bm, d⟩, ⟨sbm, st⟩, x, y, hb, hs⟩
  · rw [x, y]
    exact Eq.refl _
  · rw [x, y]
    exact ⟨hb, hs, hab.2⟩

/-- Every dictionary coding operation agrees on errors and preserves the shared
arithmetic layout and the separate GB contexts on success. -/
theorem source_sim (start : Nat) (p : JBIG2.SymbolDict.Params) (hlen : p.codeLen ≤ 63) :
    Dict.SourceSim p (JBIG2.SymbolDict.arithSource p) (source start p.limits p.toSpec)
      (ArithRel start p) where
  offset h := h.1.regs.sim.pos
  int t _ _ _ h := by
    have he := (integer_sim start _ _ hlen).int t _ _ h.1
    simp only [JBIG2.Text.arithSource, Spec.Text.arithSource, TextEquiv.ERel] at he
    simp only [JBIG2.SymbolDict.arithSource, source, JBIG2.SymbolDict.Params.codeLen_toSpec, Rel]
    exact ⟨he.1, he.2, h.2⟩
  symbolId _ _ _ h := by
    have he := (integer_sim start _ _ hlen).symbolId _ _ h.1
    simp only [JBIG2.Text.arithSource, Spec.Text.arithSource, TextEquiv.ERel] at he
    simp only [JBIG2.SymbolDict.arithSource, source, JBIG2.SymbolDict.Params.codeLen_toSpec, Rel]
    exact ⟨he.1, he.2, h.2⟩
  direct _ _ w h _ _ hab := direct_sim w h hab
  refine hr w h ref dx dy _ _ hab := single_sim hr w h ref dx dy hab
  aggregate hr w h n syms _ _ _ _ hab := aggregate_sim hr hlen w h n syms hab
  collective _ _ _ _ _ _ h := by
    simp only [JBIG2.SymbolDict.arithSource, source, h.1.regs.sim.pos, Rel]

/-- Decode arithmetic data in supplied contexts, rejecting the Huffman flag at
the initial arithmetic offset. -/
def decode (start : Nat) (limits : Option Limits) (sp : SymbolDict.Params)
    (st : SymbolDict.ArithState) : Except Error (SymbolDict.Result × SymbolDict.ArithState) :=
  if sp.huff then .error (Error.unsupported .symbolDict (start + st.mq.pos) 0 2)
  else Dict.decode limits sp (source start limits sp) st

/-- The complete dictionary procedure preserves both returned symbols and the
coding state from any related initial states, with exact errors. -/
theorem decode_sim (hlen : p.codeLen ≤ 63) (hab : ArithRel start p a b) :
    Rel (fun x y => x.1.toSpec = y.1 ∧ ArithRel start p x.2 y.2)
      (JBIG2.SymbolDict.decodeArith p a.d a.gb)
      (decode start p.limits p.toSpec b) := by
  unfold JBIG2.SymbolDict.decodeArith decode
  rw [show p.toSpec.huff = p.huff from rfl]
  split
  · rw [hab.1.regs.sim.pos]
    exact Eq.refl _
  · exact Dict.decode_sim (source_sim start p hlen) hab

/-- Fresh MQ registers and integer contexts with supplied bitmap contexts.
The returned lists are precisely the two context sets available for retention. -/
def run (L : Limits) (sp : SymbolDict.Params) (r : Reader) (gb gr : MQ.Contexts) :
    Except Error (SymbolDict.Result × MQ.Contexts × MQ.Contexts) :=
  (decode r.pos (some L) sp
    ⟨MQ.initdec (segment r.data r.pos r.stop), IntCxs.fresh sp.codeLen, gb, gr⟩).map
    fun x => (x.1, x.2.gb, x.2.gr)

/-- The packed GR prefix and the separate GB array extract to the two final
context lists. Integer and ID contexts are private to the segment. -/
theorem run_eq {L : Limits} (r : Reader) (hp : p.limits = some L) (hlen : p.codeLen ≤ 63)
    {gb gr : ByteArray} {bs rs : MQ.Contexts} (hb : CxRel gb bs) (hr : CxRel gr rs)
    (hl : gr.size = JBIG2.SymbolDict.refineContextCount p) :
    (JBIG2.SymbolDict.decodeArith p
      (Dec.ofReader r (gr ++ JBIG2.MQ.freshContexts (IntDecode.intContextsSize p.codeLen))) gb
    ).map (fun x => (x.1.toSpec, cxOf x.2.gb,
      cxOf (x.2.d.cx.extract 0 (JBIG2.SymbolDict.refineContextCount p)))) =
      run L p.toSpec r bs rs := by
  have he := decode_sim hlen (SymbolSegment.initial_rel p r hb hr hl)
  rw [hp] at he
  unfold run
  dsimp only at he
  rcases Dict.step he with ⟨e, x, y⟩ | ⟨u, v, x, y, hr, hs⟩
  · rw [x, y]
    rfl
  · rw [x, y]
    exact congrArg Except.ok (Prod.ext hr (Prod.ext hs.2.cxOf_eq
      (SymbolSegment.extract_eq hs.1.gr hs.1.grLen)))

/-- Check the symbol counts and both retained context lengths before entering
the arithmetic dictionary procedure. -/
def decodeArith (L : Limits) (hd : SymbolDictHeader) (inputs : List Bitmap) (r : Reader)
    (init : Option SymbolContexts) :
    Except Error (SymbolDict.Result × MQ.Contexts × MQ.Contexts) := do
  SymbolSegment.checkDict L hd inputs.length r.pos
  let sp := SymbolDict.Params.ofHeader hd inputs
  let g := SymbolDict.genericContextCount sp
  let n := SymbolDict.refineContextCount sp
  match init with
  | none => run L sp r (MQ.freshContexts g) (MQ.freshContexts n)
  | some c =>
    if c.gb.length = g ∧ c.gr.length = n then run L sp r c.gb c.gr
    else throw (Error.malformed .symbolDict r.pos 1 22)

private theorem project {L : Limits} (r : Reader) (hp : p.limits = some L) (hlen : p.codeLen ≤ 63)
    {gb gr : ByteArray} {bs rs : MQ.Contexts} (hb : CxRel gb bs) (hr : CxRel gr rs)
    (hl : gr.size = JBIG2.SymbolDict.refineContextCount p) :
    (do
      let (res, st) ← JBIG2.SymbolDict.decodeArith p
        (Dec.ofReader r (gr ++ JBIG2.MQ.freshContexts (IntDecode.intContextsSize p.codeLen))) gb
      pure (res, st.gb, st.d.cx.extract 0 (JBIG2.SymbolDict.refineContextCount p)) :
      Except Error (JBIG2.SymbolDict.Result × ByteArray × ByteArray)).map
      (fun x => (x.1.toSpec, cxOf x.2.1, cxOf x.2.2)) = run L p.toSpec r bs rs := by
  rw [← run_eq r hp hlen hb hr hl]
  cases JBIG2.SymbolDict.decodeArith p
    (Dec.ofReader r (gr ++ JBIG2.MQ.freshContexts (IntDecode.intContextsSize p.codeLen))) gb <;> rfl

/-- Arithmetic segment equivalence with arbitrary input symbols and optional
retained contexts. All failures agree, including length mismatches and
rejections in nested aggregates. -/
theorem decodeArith_eq (L : Limits) (hd : SymbolDictHeader) (inputs : Array JBIG2.Bitmap)
    (r : Reader) (init : Option JBIG2.SymbolContexts) :
    (JBIG2.SymbolSegment.decodeArith L hd inputs r init).map
      (fun x => (x.1.toSpec, cxOf x.2.1, cxOf x.2.2)) =
      decodeArith L hd (inputs.toList.map JBIG2.Bitmap.toSpec) r
        (init.map JBIG2.SymbolContexts.toSpec) := by
  unfold JBIG2.SymbolSegment.decodeArith decodeArith
  rw [List.length_map, Array.length_toList, ← SymbolSegment.checkDict_eq]
  cases hc : JBIG2.SymbolDict.checkDict L hd inputs.size r.pos with
  | error => rfl
  | ok u =>
    cases u
    let p := JBIG2.SymbolDict.Params.ofHeader hd inputs (some L)
    have hl : p.codeLen ≤ 63 := checkDict_codeLen hc
    cases init with
    | none =>
      exact project (p := p) r rfl hl (freshContexts_rel _) (freshContexts_rel _)
        (JBIG2.MQ.freshContexts_size _)
    | some c =>
      simp only [bind, Except.bind, Option.map_some, ← JBIG2.SymbolDict.Params.toSpec_ofHeader
        hd inputs (some L), JBIG2.SymbolDict.genericContextCount_toSpec,
        JBIG2.SymbolDict.refineContextCount_toSpec, ← c.toSpec_rel.1.1, ← c.toSpec_rel.2.1]
      split
      · rename_i h
        exact project (p := p) r rfl hl c.toSpec_rel.1 c.toSpec_rel.2 h.2
      · rfl

end JBIG2.Spec.Diagnostic.DictArith
