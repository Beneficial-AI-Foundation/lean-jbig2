import JBIG2Spec.Diagnostic.Dict

/-!
# Dictionary height classes and exports with diagnostics (Plan.md §§4–5, T.88 6.5.5 and 6.5.10)

The diagnostic procedure accumulates the new symbol list and an export flag
for every input and new symbol. The height loop records work after each
class, including collective classes, and bounds empty classes separately.
Every error preserves its offset and numeric fields under source simulation.
-/

namespace JBIG2.Spec.Diagnostic.Dict

open JBIG2.Spec.SymbolDict (Params Loop Result nextHeight selectExported
  emptyClassLimit heightClassFuel exportRunLimit)
open SymbolDictEquiv (LoopRel loopRel_addClass sizesWork classWork_eq flagIdx
  flagIdx_append flagIdx_replicate pushRange_toList selectExported_flagIdx newSymbols_toSpec)

variable {σ τ : Type} {p : JBIG2.SymbolDict.Params} {fs : JBIG2.SymbolDict.Source σ}
  {ss : Source τ} {R : σ → τ → Prop}

/-- Height classes of 6.5.5 step 4. The empty-class budget is tested after
the collective bitmap, at the resulting stream offset. -/
def heightLoop (limits : Option Limits) (sp : Params) (src : Source τ) :
    Nat → Nat → Nat → Loop → τ → Except Error (Loop × τ)
  | 0, _, _, st, s =>
    if sp.numNewSyms ≤ st.sizes.length then .ok (st, s)
    else
      let bound := heightClassFuel sp.numNewSyms
      .error (Error.limitExceeded .work .symbolDict (src.offset s) (bound + 1) bound)
  | fuel + 1, empties, work, st, s => do
    if sp.numNewSyms ≤ st.sizes.length then return (st, s)
    let (dh, s) ← src.value .iadh s
    match nextHeight st.hcHeight dh with
    | none => throw (Error.malformed .symbolDict (src.offset s) 0 8)
    | some h =>
      let (ws, bs, s) ← classLoop limits sp src h (sp.inputSymbols ++ st.newSyms)
        (sp.numNewSyms - st.sizes.length) 0 work [] [] s
      let (bms, s) ← finishClass limits sp src h ws bs s
      let work := work + sizesWork (ws.map (·, h))
      let st := st.addClass h ws bms
      if ws.length = 0 then
        match empties with
        | 0 =>
          let bound := emptyClassLimit sp.numNewSyms
          throw (Error.limitExceeded .work .symbolDict (src.offset s) (bound + 1) bound)
        | e + 1 => heightLoop limits sp src fuel e work st s
      else heightLoop limits sp src fuel empties work st s

/-- Alternating runs of export flags (6.5.10 steps 2–5). A negative or
overshooting run reports the index at which it began. -/
def exportLoop (src : Source τ) (total : Nat) :
    Nat → Nat → Bool → List Bool → τ → Except Error (List Bool × τ)
  | 0, _, _, _, s =>
    let bound := exportRunLimit total
    .error (Error.limitExceeded .work .symbolDict (src.offset s) (bound + 1) bound)
  | fuel + 1, index, cur, flags, s => do
    let (run, s) ← src.value .iaex s
    if run < 0 ∨ total < index + run.toNat then
      throw (Error.malformed .symbolDict (src.offset s) index 9)
    let flags := flags ++ List.replicate run.toNat cur
    if index + run.toNat = total then return (flags, s)
    exportLoop src total fuel (index + run.toNat) (!cur) flags s

/-- Select exported symbols in order, checking SDNUMEXSYMS against their count. -/
def finish (sp : Params) (st : Loop) (flags : List Bool) (offset : Nat) : Except Error Result :=
  let exported := selectExported (sp.inputSymbols ++ st.newSyms) flags
  if exported.length = sp.numExSyms then .ok ⟨exported, st.newSyms, st.sizes⟩
  else .error (Error.malformed .symbolDict offset exported.length 10)

/-- The full dictionary procedure over an arithmetic or Huffman diagnostic source.
Empty height classes and alternating export runs have separate structural
work limits `emptyClassLimit` and `exportRunLimit`. -/
def decode (limits : Option Limits) (sp : Params) (src : Source τ) (s : τ) :
    Except Error (Result × τ) := do
  let (st, s) ← heightLoop limits sp src (heightClassFuel sp.numNewSyms) (emptyClassLimit sp.numNewSyms) 0
    ⟨[], [], 0⟩ s
  let (flags, s) ← exportLoop src sp.total (exportRunLimit sp.total) 0 false [] s
  let res ← finish sp st flags (src.offset s)
  pure (res, s)

/-- Step 4 for arbitrary sources, including empty classes and collective reads. -/
theorem heightLoop_sim (hs : SourceSim p fs ss R)
    (fuel empties work : Nat) (st : JBIG2.SymbolDict.Loop) (sst : Loop)
    {a : σ} {b : τ} (hst : LoopRel p st sst) (hr : R a b) :
    Rel (fun x y => LoopRel p x.1 y.1 ∧ R x.2 y.2)
      (JBIG2.SymbolDict.heightLoop p fs fuel empties work st a)
      (heightLoop p.limits p.toSpec ss fuel empties work sst b) := by
  have hn : p.toSpec.numNewSyms = p.numNewSyms := rfl
  induction fuel generalizing empties work st sst a b with
  | zero =>
    rw [JBIG2.SymbolDict.heightLoop, heightLoop, hn, ← hst.2.1, Array.length_toList]
    split
    · exact ⟨hst, hr⟩
    · rw [hs.offset hr]; rfl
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
    rcases read_step (value_sim hs .iadh trivial hr) with
      ⟨e, x, y⟩ | ⟨dh, a₁, b₁, x, y, h₁⟩
    · rw [x, y]; rfl
    simp only [x, y, bind, Except.bind, hs.offset h₁]
    cases nextHeight hc0 dh with
    | none => rfl
    | some h =>
      simp only
      have hw := classLoop_sim hs h (p.toSpec.inputSymbols ++ newSyms)
        (p.numNewSyms - sizes.size) 0 work #[] syms [] (by rw [hsy, List.append_nil])
        (fun _ => rfl) h₁
      rw [Array.toList_empty] at hw
      rcases step hw with ⟨e, x, y⟩ |
        ⟨⟨ws, syms₁, a₂⟩, ⟨l, bs, b₂⟩, x, y, hw, hy, hb, h₂⟩
      · rw [x, y]; rfl
      change ws.toList = l at hw
      simp only [x, y, ← hw]
      have hf := finishClass_sim hs h ws syms₁
        (p.toSpec.inputSymbols ++ newSyms) bs hy hb h₂
      rcases step hf with ⟨e, x, y⟩ | ⟨⟨syms₂, a₃⟩, ⟨bms, b₃⟩, x, y, hy', h₃⟩
      · rw [x, y]; rfl
      simp only [x, y, classWork_eq, Array.length_toList, hs.offset h₃]
      have hr' := loopRel_addClass (p := p) (syms := syms₂) (newSyms := newSyms)
        (bs := bms) (sizes := sizes) (hc0 := hc0) (hc1 := hc0) (hh := h) (ws := ws) hy'
      have recur := fun e => ih e (work + sizesWork (ws.toList.map (·, h))) _ _
        (a := a₃) (b := b₃) hr' h₃
      split
      · cases empties with
        | zero => rfl
        | succ e => exact recur e
      · exact recur empties

/-- The packed list of indices is precisely the set of true flags. The offset
on failure is the source offset at the corresponding point of the run. -/
theorem exportLoop_sim (hs : SourceSim p fs ss R) (total fuel index : Nat)
    (cur : Bool) (idx : Array Nat) (flags : List Bool) {a : σ} {b : τ}
    (hidx : idx.toList = flagIdx 0 flags) (hlen : flags.length = index) (hr : R a b) :
    Rel (fun x y => x.1.toList = flagIdx 0 y.1 ∧ R x.2 y.2)
      (JBIG2.SymbolDict.exportLoop fs total fuel index cur idx a)
      (exportLoop ss total fuel index cur flags b) := by
  induction fuel generalizing index cur idx flags a b with
  | zero =>
    rw [JBIG2.SymbolDict.exportLoop, exportLoop, hs.offset hr]
    rfl
  | succ fuel ih =>
    rw [JBIG2.SymbolDict.exportLoop, exportLoop]
    rcases read_step (value_sim hs .iaex trivial hr) with
      ⟨e, x, y⟩ | ⟨run, a₁, b₁, x, y, h₁⟩
    · rw [x, y]; rfl
    simp only [x, y, bind, Except.bind, hs.offset h₁]
    split
    · rfl
    · have placed : (if cur then JBIG2.SymbolDict.pushRange idx index run.toNat else idx).toList =
          flagIdx 0 (flags ++ List.replicate run.toNat cur) := by
        cases cur <;> simp [pushRange_toList, flagIdx_append, flagIdx_replicate, hidx, hlen]
      by_cases done : index + run.toNat = total
      · simp only [done, ↓reduceIte]
        exact ⟨placed, h₁⟩
      · simp only [done, ↓reduceIte]
        exact ih _ _ _ _ placed (by simp [hlen]) h₁

/-- `finish` (the result and the SDNUMEXSYMS check) is simulated. -/
theorem finish_sim (p : JBIG2.SymbolDict.Params) {st : JBIG2.SymbolDict.Loop}
    {sst : Spec.SymbolDict.Loop} {idx : Array Nat} {flags : List Bool} (o : Nat)
    (hst : LoopRel p st sst) (hidx : idx.toList = flagIdx 0 flags) :
    Rel (fun x y => x.toSpec = y) (JBIG2.SymbolDict.finish p st idx o)
      (finish p.toSpec sst flags o) := by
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
  unfold JBIG2.SymbolDict.finish finish
  have hn : p.toSpec.numExSyms = p.numExSyms := rfl
  simp only [hn, ← hlen]
  by_cases hs : (idx.filterMap (st.syms[·]?)).size = p.numExSyms
  · simp only [hs, ↓reduceIte, Rel, JBIG2.SymbolDict.Result.toSpec,
      JBIG2.SymbolDict.Result.newSymbols]
    rw [hex, newSymbols_toSpec hst.1, hst.2.1]
  · simp only [hs, ↓reduceIte, Rel]

/-- C9 for all dictionary modes under the source hypotheses. All new symbols,
sizes, exported symbols and the final source state agree, or both sides return the same error. -/
theorem decode_sim (hs : SourceSim p fs ss R)
    {a : σ} {b : τ} (hr : R a b) :
    Rel (fun x y => x.1.toSpec = y.1 ∧ R x.2 y.2)
      (JBIG2.SymbolDict.decode p fs a) (decode p.limits p.toSpec ss b) := by
  unfold JBIG2.SymbolDict.decode decode
  rw [show p.toSpec.numNewSyms = p.numNewSyms from rfl, JBIG2.SymbolDict.Params.total_toSpec]
  have hh := heightLoop_sim hs (heightClassFuel p.numNewSyms) (emptyClassLimit p.numNewSyms) 0
    ⟨p.inputSymbols, #[], 0⟩ ⟨[], [], 0⟩ ⟨by simp [JBIG2.SymbolDict.Params.toSpec], rfl, rfl⟩ hr
  rcases step hh with ⟨e, x, y⟩ | ⟨⟨st, a₁⟩, ⟨sst, b₁⟩, x, y, hst, h₁⟩
  · rw [x, y]; rfl
  simp only [x, y, bind, Except.bind]
  have he := exportLoop_sim hs p.total (exportRunLimit p.total) 0 false #[] [] rfl rfl h₁
  rcases step he with ⟨e, x, y⟩ | ⟨⟨idx, a₂⟩, ⟨flags, b₂⟩, x, y, hidx, h₂⟩
  · rw [x, y]; rfl
  simp only [x, y, ← hs.offset h₂]
  have hf := finish_sim (st := st) (sst := sst) (idx := idx) (flags := flags)
    p (fs.offset a₂) hst hidx
  rcases step hf with ⟨e, x, y⟩ | ⟨u, v, x, y, huv⟩
  · rw [x, y]; rfl
  rw [x, y]
  exact ⟨huv, h₂⟩

end JBIG2.Spec.Diagnostic.Dict
