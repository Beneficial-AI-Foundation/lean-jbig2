import JBIG2Spec.Decode.Stored
import JBIG2Spec.SymbolDictEquiv.Region

/-!
# Retained bitmap contexts (Plan.md §§4–5, T.88 7.4.2.2, E.3.7–8)

Retained arithmetic dictionaries restore GB_stats and GR_stats but reset the
integer contexts. The implementation prefixes GR_stats to the integer array.
The specification keeps separate lists throughout. The Huffman path carries
only GR_stats. The count and context-size guards retain their exact errors. A failed
C9 procedure has no diagnostic in the list specification and returns `none`.
-/

namespace JBIG2.Spec.SymbolSegment

open JBIG2.MQ (Dec ctxGet)
open MQEquiv (CxRel segment freshContexts_rel)
open IntCodeEquiv (SliceRel cxOf IntCxs regs_init sliceRel_fresh)
open SymbolDictEquiv
open SymbolDictEquiv.HuffmanSource (TablesOK)
open HuffmanEquiv (WellCoded)

private theorem ctxGet_eq {cx : ByteArray} {i : Nat} (h : i < cx.size) :
    ctxGet cx i = cx[i] := by
  unfold ctxGet
  rw [dite_eq_left h]
  rfl

private theorem slice_prefix {gr : ByteArray} {cxs : MQ.Contexts} (h : CxRel gr cxs) (ints : ByteArray) :
    SliceRel (gr ++ ints) 0 cxs := by
  refine ⟨by simp [← h.1], fun k hk => ?_⟩
  have hlt : k < gr.size := by rwa [h.1]
  rw [Nat.zero_add, ← h.2 k, ctxGet_eq (by rw [ByteArray.size_append]; omega),
    ByteArray.getElem_append_left hlt, ctxGet_eq hlt]

private theorem slice_suffix (gr : ByteArray) {ints : ByteArray} {off : Nat} {cxs : MQ.Contexts}
    (h : SliceRel ints off cxs) : SliceRel (gr ++ ints) (gr.size + off) cxs := by
  have hb := h.1
  refine ⟨by rw [ByteArray.size_append]; omega, fun k hk => ?_⟩
  rw [← h.2 k hk, ctxGet_eq (by rw [ByteArray.size_append]; omega),
    ByteArray.getElem_append_right (by omega), ctxGet_eq (by omega)]
  simp [Nat.add_assoc]

/-- Reading back the refinement prefix loses no states. The slice bound
ensures that extraction cannot truncate it. -/
theorem extract_eq {cx : ByteArray} {gr : MQ.Contexts} {n : Nat}
    (h : SliceRel cx 0 gr) (hl : gr.length = n) : cxOf (cx.extract 0 n) = gr := by
  have hb : n ≤ cx.size := by simpa [hl] using h.1
  have he : (cx.extract 0 n).size = n := by simp [Nat.min_eq_left hb]
  have hr := IntCodeEquiv.cxRel_cxOf (cx.extract 0 n)
  apply List.ext_getElem (hr.1.symm.trans (he.trans hl.symm))
  intro i hi hj
  have hv := h.2 i hj
  rw [Nat.zero_add, ctxGet_eq (by omega)] at hv
  have ht := hr.2 i
  rw [ctxGet_eq (by omega), ByteArray.getElem_extract] at ht
  simp only [Nat.zero_add, hv] at ht
  simpa only [MQ.Contexts.get, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hj, Option.getD_some] using ht.symm

/-- A retained prefix followed by fresh integer contexts represents the
separate context lists used by the arithmetic specification. -/
theorem initial_rel (p : JBIG2.SymbolDict.Params) (r : Reader)
    {gb gr : ByteArray} {bs rs : MQ.Contexts} (hb : CxRel gb bs) (hr : CxRel gr rs)
    (hl : gr.size = JBIG2.SymbolDict.refineContextCount p) :
    Arithmetic.ArithRel r.pos p
      ⟨Dec.ofReader r (gr ++ JBIG2.MQ.freshContexts (IntDecode.intContextsSize p.codeLen)), gb⟩
      ⟨MQ.initdec (segment r.data r.pos r.stop), IntCxs.fresh p.toSpec.codeLen, bs, rs⟩ := by
  have hx (cx : ByteArray) : (Dec.ofReader r cx).cx = cx := by
    unfold Dec.ofReader Dec.init
    dsimp only
    rw [MQEquiv.bytein_cx]
  rw [JBIG2.SymbolDict.Params.codeLen_toSpec]
  refine ⟨⟨regs_init _ _ _ _, hr.1.symm.trans hl, ?_, fun _ => MQ.freshContexts_length _,
    fun t => ?_, MQ.freshContexts_length _, ?_⟩, hb⟩ <;> simp only [hx, ← hl]
  · exact slice_prefix hr _
  · have ht := IntDecode.IAxKind.offset_add_le t
    apply slice_suffix
    exact sliceRel_fresh _ _ IntDecode.iaxContexts
      (Nat.le_trans ht (Nat.le_add_right _ _))
  · apply slice_suffix
    exact sliceRel_fresh _ _ (2 ^ p.codeLen) (by unfold IntDecode.intContextsSize; omega)

/-- Arithmetic dictionary data with supplied bitmap coding contexts and
fresh integer contexts. Only the result, GB_stats and GR_stats survive. -/
def runArith (L : Limits) (sp : SymbolDict.Params) (r : Reader) (gb gr : MQ.Contexts) :
    Option (SymbolDict.Result × MQ.Contexts × MQ.Contexts) :=
  (Region.decodeArith (some L) sp
    ⟨MQ.initdec (segment r.data r.pos r.stop), IntCxs.fresh sp.codeLen, gb, gr⟩).map
    fun x => (x.1, x.2.gb, x.2.gr)

/-- Huffman dictionary data with supplied GR_stats. -/
def runHuffman (L : Limits) (sp : SymbolDict.Params) (tb : SymbolDict.HuffTables)
    (r : Reader) (gr : MQ.Contexts) : Option (SymbolDict.Result × MQ.Contexts) :=
  (Region.decodeHuffman (some L) sp tb (BitReader.ofReader r .symbolDict).remBits gr).map
    fun x => (x.1, x.2.2)

/-- Retained arithmetic contexts agree on every successful run. Either
procedure fails exactly when the other fails. -/
theorem runArith_eq {L : Limits} {p : JBIG2.SymbolDict.Params} (r : Reader)
    (hp : p.limits = some L) (hlen : p.codeLen ≤ 63) {gb gr : ByteArray} {bs rs : MQ.Contexts}
    (hb : CxRel gb bs) (hr : CxRel gr rs) (hl : gr.size = JBIG2.SymbolDict.refineContextCount p) :
    (JBIG2.SymbolDict.decodeArith p
      (Dec.ofReader r (gr ++ JBIG2.MQ.freshContexts (IntDecode.intContextsSize p.codeLen))) gb
    ).toOption.map (fun x => (x.1.toSpec, cxOf x.2.gb,
      cxOf (x.2.d.cx.extract 0 (JBIG2.SymbolDict.refineContextCount p)))) =
      runArith L p.toSpec r bs rs := by
  have he := Region.decodeArith_sim hlen (initial_rel p r hb hr hl)
  rw [hp] at he
  unfold runArith
  generalize JBIG2.SymbolDict.decodeArith _ _ _ = F at he ⊢
  generalize Region.decodeArith _ _ _ = S at he ⊢
  cases F <;> cases S
  · rfl
  · exact he.elim
  · exact he.elim
  · exact congrArg some (Prod.ext he.1 (Prod.ext he.2.2.cxOf_eq
      (extract_eq he.2.1.gr he.2.1.grLen)))

/-- The Huffman procedure returns the same GR_stats, including updates
from both single-instance symbols and nested text refinements. -/
theorem runHuffman_eq {L : Limits} {p : JBIG2.SymbolDict.Params} (r : Reader)
    (hp : p.limits = some L) {tb : JBIG2.SymbolDict.HuffTables}
    (ht : TablesOK tb) (hm : WellCoded tb.bmSize.codes)
    {gr : ByteArray} {rs : MQ.Contexts} (hr : CxRel gr rs) :
    (JBIG2.SymbolDict.decodeHuffman p tb (BitReader.ofReader r .symbolDict) gr).toOption.map
      (fun x => (x.1.toSpec, cxOf x.2.2)) = runHuffman L p.toSpec tb.toSpec r rs := by
  have he := Region.decodeHuffman_sim p ht hm (BitReader.ofReader r .symbolDict) hr
  rw [hp] at he
  unfold runHuffman
  generalize JBIG2.SymbolDict.decodeHuffman _ _ _ _ = F at he ⊢
  generalize Region.decodeHuffman _ _ _ _ _ = S at he ⊢
  cases F <;> cases S
  · rfl
  · exact he.elim
  · exact he.elim
  · exact congrArg some (Prod.ext he.1 he.2.gr.cxOf_eq)

/-- Count checks in stream order, including the symbol-ID code length. -/
def checkDict (L : Limits) (hd : SymbolDictHeader) (n off : Nat) : Except Error Unit := do
  L.check .symbolsPerDict hd.numNewSyms .symbolDict off
  L.check .symbolsPerDict hd.numExSyms .symbolDict off
  L.check .symbolsTotal (n + hd.numNewSyms) .symbolDict off
  let len := SymbolDict.ceilLog2 (n + hd.numNewSyms)
  if len ≤ 63 then pure ()
  else throw (Error.limitExceeded .symbolsTotal .symbolDict off len 63)

/-- Count checks preserve the entire diagnostic, including its offset. -/
theorem checkDict_eq (L : Limits) (hd : SymbolDictHeader) (n off : Nat) :
    JBIG2.SymbolDict.checkDict L hd n off = checkDict L hd n off := rfl

/-- Arithmetic segment run. The outer result reports guard errors and the
inner option distinguishes C9 success from failure. -/
def decodeArith (L : Limits) (hd : SymbolDictHeader) (inputs : List Bitmap) (r : Reader)
    (start : Option SymbolContexts) :
    Except Error (Option (SymbolDict.Result × MQ.Contexts × MQ.Contexts)) := do
  checkDict L hd inputs.length r.pos
  let sp := SymbolDict.Params.ofHeader hd inputs
  let g := SymbolDict.genericContextCount sp
  let n := SymbolDict.refineContextCount sp
  match start with
  | none => pure (runArith L sp r (MQ.freshContexts g) (MQ.freshContexts n))
  | some c =>
    if c.gb.length = g ∧ c.gr.length = n then pure (runArith L sp r c.gb c.gr)
    else throw (Error.malformed .symbolDict r.pos 1 22)

/-- Huffman segment run. Only the refinement context count is checked. -/
def decodeHuffman (L : Limits) (hd : SymbolDictHeader) (inputs : List Bitmap)
    (tb : SymbolDict.HuffTables) (r : Reader) (start : Option SymbolContexts) :
    Except Error (Option (SymbolDict.Result × MQ.Contexts)) := do
  checkDict L hd inputs.length r.pos
  let sp := SymbolDict.Params.ofHeader hd inputs
  let n := SymbolDict.refineContextCount sp
  match start with
  | none => pure (runHuffman L sp tb r (MQ.freshContexts n))
  | some c =>
    if c.gr.length = n then pure (runHuffman L sp tb r c.gr)
    else throw (Error.malformed .symbolDict r.pos 1 22)

/-- Exact guard diagnostics, joint failure for the inner C9 procedure,
and equality after abstraction on success. -/
def RunRel {α β : Type} (f : α → β) (x : Except Error α) : Except Error (Option β) → Prop
  | .error e => x = .error e
  | .ok y => x.toOption.map f = y

/-- The guard and C9 layers together give identical success and failure
when the caller observes only the result and retained contexts. -/
theorem RunRel.toOption {α β : Type} {f : α → β} {x : Except Error α}
    {y : Except Error (Option β)} (h : RunRel f x y) :
    x.toOption.map f = y.toOption.join := by
  cases y with
  | error e =>
    change x = .error e at h
    rw [h]
    rfl
  | ok => exact h

private theorem projectArith {L : Limits} {p : JBIG2.SymbolDict.Params} (r : Reader)
    (hp : p.limits = some L) (hlen : p.codeLen ≤ 63)
    {gb gr : ByteArray} {bs rs : MQ.Contexts} (hb : CxRel gb bs) (hr : CxRel gr rs)
    (hl : gr.size = JBIG2.SymbolDict.refineContextCount p) :
    RunRel (fun (x : JBIG2.SymbolDict.Result × ByteArray × ByteArray) =>
        (x.1.toSpec, cxOf x.2.1, cxOf x.2.2))
      (do
        let (res, st) ← JBIG2.SymbolDict.decodeArith p
          (Dec.ofReader r (gr ++ JBIG2.MQ.freshContexts (IntDecode.intContextsSize p.codeLen))) gb
        pure (res, st.gb, st.d.cx.extract 0 (JBIG2.SymbolDict.refineContextCount p)))
      (.ok (runArith L p.toSpec r bs rs)) := by
  have he := runArith_eq r hp hlen hb hr hl
  generalize JBIG2.SymbolDict.decodeArith _ _ _ = F at he ⊢
  rcases F with e | ⟨res, st⟩ <;> exact he

private theorem projectHuffman {L : Limits} {p : JBIG2.SymbolDict.Params} (r : Reader)
    (hp : p.limits = some L) {tb : JBIG2.SymbolDict.HuffTables}
    (ht : TablesOK tb) (hm : WellCoded tb.bmSize.codes)
    {gr : ByteArray} {rs : MQ.Contexts} (hr : CxRel gr rs) :
    RunRel (fun (x : JBIG2.SymbolDict.Result × ByteArray) => (x.1.toSpec, cxOf x.2))
      (do
        let (res, _, gr') ← JBIG2.SymbolDict.decodeHuffman p tb (BitReader.ofReader r .symbolDict) gr
        pure (res, gr'))
      (.ok (runHuffman L p.toSpec tb.toSpec r rs)) := by
  have he := runHuffman_eq r hp ht hm hr
  generalize JBIG2.SymbolDict.decodeHuffman _ _ _ _ = F at he ⊢
  rcases F with e | ⟨res, br, gr'⟩ <;> exact he

/-- Arithmetic segment equivalence for arbitrary inputs and retained arrays,
including rejected counts and wrong-sized context buffers. -/
theorem decodeArith_sim (L : Limits) (hd : SymbolDictHeader) (inputs : Array JBIG2.Bitmap)
    (r : Reader) (start : Option JBIG2.SymbolContexts) :
    RunRel (fun x => (x.1.toSpec, cxOf x.2.1, cxOf x.2.2))
      (JBIG2.SymbolSegment.decodeArith L hd inputs r start)
      (decodeArith L hd (inputs.toList.map JBIG2.Bitmap.toSpec) r
        (start.map JBIG2.SymbolContexts.toSpec)) := by
  unfold JBIG2.SymbolSegment.decodeArith decodeArith
  rw [List.length_map, Array.length_toList, ← checkDict_eq]
  cases hc : JBIG2.SymbolDict.checkDict L hd inputs.size r.pos with
  | error e => rfl
  | ok u =>
    cases u
    let p := JBIG2.SymbolDict.Params.ofHeader hd inputs (some L)
    have hl : p.codeLen ≤ 63 := checkDict_codeLen hc
    cases start with
    | none =>
      exact projectArith (p := p) r rfl hl (freshContexts_rel _) (freshContexts_rel _)
        (JBIG2.MQ.freshContexts_size _)
    | some c =>
      simp only [bind, Except.bind, Option.map_some, ← JBIG2.SymbolDict.Params.toSpec_ofHeader hd inputs
        (some L), JBIG2.SymbolDict.genericContextCount_toSpec, JBIG2.SymbolDict.refineContextCount_toSpec,
        ← c.toSpec_rel.1.1, ← c.toSpec_rel.2.1]
      split
      · rename_i h
        exact projectArith (p := p) r rfl hl c.toSpec_rel.1 c.toSpec_rel.2 h.2
      · rfl

/-- Huffman segment equivalence for arbitrary input and retained arrays.
The selected tables carry the C4 certificates from the selector proof. -/
theorem decodeHuffman_sim (L : Limits) (hd : SymbolDictHeader) (inputs : Array JBIG2.Bitmap)
    {tb : JBIG2.SymbolDict.HuffTables} (ht : TablesOK tb) (hm : WellCoded tb.bmSize.codes)
    (r : Reader) (start : Option JBIG2.SymbolContexts) :
    RunRel (fun x => (x.1.toSpec, cxOf x.2))
      (JBIG2.SymbolSegment.decodeHuffman L hd inputs tb r start)
      (decodeHuffman L hd (inputs.toList.map JBIG2.Bitmap.toSpec) tb.toSpec r
        (start.map JBIG2.SymbolContexts.toSpec)) := by
  unfold JBIG2.SymbolSegment.decodeHuffman decodeHuffman
  rw [List.length_map, Array.length_toList, ← checkDict_eq]
  cases JBIG2.SymbolDict.checkDict L hd inputs.size r.pos with
  | error e => rfl
  | ok u =>
    cases u
    let p := JBIG2.SymbolDict.Params.ofHeader hd inputs (some L)
    cases start with
    | none => exact projectHuffman (p := p) r rfl ht hm (freshContexts_rel _)
    | some c =>
      simp only [bind, Except.bind, Option.map_some, ← JBIG2.SymbolDict.Params.toSpec_ofHeader hd inputs
        (some L), JBIG2.SymbolDict.refineContextCount_toSpec, ← c.toSpec_rel.2.1]
      split
      · exact projectHuffman (p := p) r rfl ht hm c.toSpec_rel.2
      · rfl

end JBIG2.Spec.SymbolSegment
