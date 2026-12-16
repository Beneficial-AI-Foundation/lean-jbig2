import JBIG2Spec.Resources.DictHeight
import JBIG2Spec.Resources.ExportState

/-!
# Dictionary body resource bounds (Plan §4 S3, T.88 6.5 and 7.4.2.2)

Compose the production height and export loops, then account for the
guarded segment body, including fresh or reused contexts. Packed requests,
logical array slots, entropy contexts and aggregate lookup cells are
reported separately. Retained bytes follow SymbolDictionary.bytes,
including re-exported input symbols. Fixed standard tables are shared.
-/

namespace JBIG2.Resources
open SymbolDict
open Spec.SymbolDict (heightClassFuel exportRunLimit)

variable {σ : Type} {L : Limits} {p : Params} {src : Source σ} {inv : σ → Prop}
  {c : DictCharges σ} {cap : DictCap} {s : σ} {extent rate : Nat}
  {finish : FinishCharges σ} {hd : SymbolDictHeader} {inputs : Array Bitmap}

/-- Counters through the first failure, or the final export selection. -/
structure DictionaryMeter (σ : Type) where
  out : Except Error (Result × σ)
  work : Nat
  bytes : Nat
  slots : Nat
  contexts : Nat
  cells : Nat

/-- Preserve the full shape needed by retained dictionary consumers. -/
structure DictResult (L : Limits) (p : Params) (r : Result) : Prop where
  symbols : r.symbols.size = p.total
  newSymbols : r.newSymbols.size = p.numNewSyms
  sizes : r.sizes.size = p.numNewSyms
  exported : r.exported.size = p.numExSyms
  indices : r.exportIndices.size = p.numExSyms
  total : r.exported.size ≤ L.maxSymbolsTotal
  count : r.exported.size ≤ L.maxSymbolsPerDict
  fits : ∀ b ∈ r.exported, Fits L b

private theorem exportBytes (xs : List Bitmap) (fits : ∀ b ∈ xs, Fits L b) (i : Nat) :
    xs.foldl (fun n b => n + b.data.size) i ≤ i + xs.length * maxPacked L := by
  induction xs generalizing i with
  | nil => simp
  | cons b xs ih =>
    have le := (fits b (by simp)).bytes
    have rest := ih (fun a ha => fits a (List.mem_cons_of_mem _ ha)) (i+b.data.size)
    rw [List.foldl_cons,List.length_cons,Nat.succ_mul]
    omega

/-- Charge shared input bitmaps again on export. -/
theorem DictResult.bytes {r : Result} (h : DictResult L p r) (cx : Option SymbolContexts) :
    SymbolDictionary.bytes ⟨r.exported,cx⟩ ≤
      L.maxSymbolsPerDict * maxPacked L +
        (match cx with | some a => a.gb.size + a.gr.size | none => 0) := by
  have f : ∀ b ∈ r.exported.toList, Fits L b := by simpa using h.fits
  have bound := exportBytes _ f 0
  rw [Array.foldl_toList,Array.length_toList,Nat.zero_add] at bound
  exact Nat.add_le_add_right (Nat.le_trans bound (Nat.mul_le_mul_right _ h.count)) _

/-- Body of 6.5.5, with no exports charged if any height iteration failed. -/
def meterDictionary (p : Params) (src : Source σ) (c : DictCharges σ)
    (finish : FinishCharges σ) (s : σ) : DictionaryMeter σ :=
  let t := meterHeights p src c finish s
  match t.out with
  | .error e => ⟨.error e,t.work,t.bytes,t.slots,0,0⟩
  | .ok (st,u) =>
    let x := meteredExports p src (c.int .iaex) st u
    ⟨x.result,t.work + (x.calls+x.cost+x.indices+x.lookups+x.selected),
      t.bytes,t.slots + (x.indices+x.selected),0,0⟩

/-- Exact errors and entropy state, independent of all size hypotheses. -/
theorem meterDictionary_eq (p : Params) (src : Source σ) (c : DictCharges σ)
    (finish : FinishCharges σ) (s : σ) :
    (meterDictionary p src c finish s).out = SymbolDict.decode p src s := by
  simp only [meterDictionary,meterHeights,meterHeightLoop_eq]
  split
  · rename_i e he
    rw [SymbolDict.decode,he]
  · rename_i st u hu
    exact decode_after_height p src _ s u st hu

/-- Loop work for one guarded dictionary, using the per-IAEX rate. -/
def dictCoreWork (L : Limits) (cap : DictCap) (extent rate : Nat) :=
  heightWork L cap extent (heightClassFuel L.maxSymbolsPerDict) L.maxSymbolsPerDict +
    (exportRunLimit L.maxSymbolsTotal * (1 + rate) + 3 * L.maxSymbolsTotal)

/-- Logical bitmap requests in all classes. -/
def dictCoreBytes (L : Limits) :=
  heightBytes L (heightClassFuel L.maxSymbolsPerDict) L.maxSymbolsPerDict

/-- New width, bitmap, size, index and output reference slots. -/
def dictCoreSlots (L : Limits) := 4 * L.maxSymbolsPerDict + 2 * L.maxSymbolsTotal

/-- All paths meet the bounds. The final source invariant includes IAEX. -/
structure CoreBound (L : Limits) (p : Params) (inv : σ → Prop) (cap : DictCap)
    (extent rate : Nat) (m : DictionaryMeter σ) : Prop where
  work : m.work ≤ dictCoreWork L cap extent rate
  bytes : m.bytes ≤ dictCoreBytes L
  slots : m.slots ≤ dictCoreSlots L
  post : ∀ r u, m.out = .ok (r,u) → DictResult L p r ∧ inv u

/-- Compose the two loops under the exact conditions of checkDict. -/
theorem DictContract.dictionary (hc : DictContract L p src inv c cap)
    (hl : p.limits = some L) (hf : FinishContract L p src inv finish extent)
    (charge : ∀ u, c.int .iaex u ≤ rate) (hs : inv s)
    (fits : ∀ b ∈ p.inputSymbols, Fits L b) (hn : p.numNewSyms ≤ L.maxSymbolsPerDict)
    (he : p.numExSyms ≤ L.maxSymbolsPerDict) (ht : p.total ≤ L.maxSymbolsTotal) :
    CoreBound L p inv cap extent rate (meterDictionary p src c finish s) := by
  obtain ⟨_,height⟩ := hc.heights hl hf hs fits
  obtain ⟨_,_,_,_,hw,hb,hk,_⟩ := height.limits hn
  simp only [meterDictionary]
  split
  · exact ⟨Nat.le_trans hw (Nat.le_add_right ..),hb,Nat.le_trans hk (Nat.le_add_right ..),
      fun _ _ ok => by cases ok⟩
  · rename_i st u hu
    obtain ⟨_,done⟩ := height.post st u hu
    obtain ⟨ew,ek⟩ := exports_limits L p src charge st u ht
    obtain ⟨_,_,_,_,_,post⟩ := exports_bound p src charge st u
    refine ⟨Nat.add_le_add hw ew,hb,Nat.add_le_add hk ek,?_⟩
    intro r v ok
    obtain ⟨shape,_,_⟩ := post r v ok done.total
    obtain ⟨ex,ids,num,_,sub,symbols,_,sizes,new⟩ := shape
    have selected : ∀ b ∈ r.exported, Fits L b := by
      intro b mem
      have inside := sub.subset (show b ∈ r.exported.toList by simpa using mem)
      exact done.fits _ (by simpa using inside)
    exact ⟨⟨by rw [symbols,done.total],new,by rw [sizes,done.size],ex,ids,
      Nat.le_trans (Nat.le_of_eq ex) (Nat.le_trans num ht),
      Nat.le_trans (Nat.le_of_eq ex) he,selected⟩,hc.exports_inv done.state ok⟩

/-- Include even reused GB and GR blocks, the fresh integer block, their
append and enough space for the returned refinement prefix. -/
def dictBodyContexts (L : Limits) := 65536 + 2 * maxTextContexts L + 8192

/-- Aggregate tables, counting fixed standard references separately. -/
def dictBodyCells (L : Limits) := 8 * (4096 + 257 * textLines L) + 4096 + 65 * L.maxSymbolsTotal

/-- A common bound for the two bodies. Charge a fixed dispatch for each
guard, context selection, mode check and output conversion, and charge
the full context allowance for initialization, append and extraction. -/
def dictBodyWork (L : Limits) (extent : Nat) :=
  4 + dictBodyContexts L + indexBudget L.maxSymbolsTotal 63 +
    max (dictCoreWork L (arithDictCap L) 0 38)
      (dictCoreWork L (dictHuffCap L) extent (huffReadBudget 22 32))

/-- Common bound under the remaining input bytes. The caller gets exact
sizes for the contexts available for optional retention. -/
structure DictBodyBound (L : Limits) (p : Params) (extent : Nat) (keep : σ → Prop)
    (m : DictionaryMeter σ) : Prop where
  work : m.work ≤ dictBodyWork L extent
  bytes : m.bytes ≤ dictCoreBytes L
  slots : m.slots ≤ dictCoreSlots L
  contexts : m.contexts ≤ dictBodyContexts L
  cells : m.cells ≤ dictBodyCells L
  post : ∀ r u, m.out = .ok (r,u) → DictResult L p r ∧ keep u

private def reject (e : Error) (cx : Nat := 0) : DictionaryMeter σ :=
  ⟨.error e,4+cx,0,0,cx,0⟩

private theorem rejected {keep : σ → Prop} {cx : Nat} (e : Error) (le : cx ≤ dictBodyContexts L) :
    DictBodyBound L p extent keep (reject e cx) :=
  ⟨by simp only [reject,dictBodyWork]; omega, Nat.zero_le _,Nat.zero_le _,le,Nat.zero_le _,
    fun _ _ ok => by cases ok⟩

variable {τ : Type}

private def wrap (m : DictionaryMeter σ) (f : σ → τ) (cx build cells : Nat) :
    DictionaryMeter τ :=
  ⟨m.out.map (fun (r,s) => (r,f s)),4+cx+build+m.work,m.bytes,m.slots,cx,cells⟩

private theorem wrapped {keep : τ → Prop} {cx build cells input : Nat} {m : DictionaryMeter σ}
    {f : σ → τ} (core : CoreBound L p inv cap input rate m)
    (limit : dictCoreWork L cap input rate ≤
      max (dictCoreWork L (arithDictCap L) 0 38)
        (dictCoreWork L (dictHuffCap L) extent (huffReadBudget 22 32)))
    (cxLimit : cx ≤ dictBodyContexts L) (buildLimit : build ≤ indexBudget L.maxSymbolsTotal 63)
    (cellsLimit : cells ≤ dictBodyCells L) (kept : ∀ s, inv s → keep (f s)) :
    DictBodyBound L p extent keep (wrap m f cx build cells) := by
  refine ⟨Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left cxLimit 4) buildLimit)
    (Nat.le_trans core.work limit),core.bytes,core.slots,cxLimit,cellsLimit,?_⟩
  intro r u ok
  simp only [wrap,Except.map] at ok
  split at ok
  · contradiction
  · rename_i pair good
    obtain ⟨a,v⟩ := pair
    cases ok
    obtain ⟨result,state⟩ := core.post _ _ good
    exact ⟨result,kept _ state⟩

private def startA (p : Params) (pos : Nat) (start : Option SymbolContexts) :
    Except Error (ByteArray × ByteArray) :=
  match start with
  | some cx =>
    if cx.gb.size = genericContextCount p ∧ cx.gr.size = refineContextCount p then
      .ok (cx.gb,cx.gr)
    else .error (.malformed .symbolDict pos 1 22)
  | none => .ok (freshGeneric p,MQ.freshContexts (refineContextCount p))

private def startH (p : Params) (pos : Nat) (start : Option SymbolContexts) :
    Except Error ByteArray :=
  match start with
  | some cx =>
    if cx.gr.size = refineContextCount p then .ok cx.gr
    else .error (.malformed .symbolDict pos 1 22)
  | none => .ok (MQ.freshContexts (refineContextCount p))

private theorem startA_sizes {pos : Nat} {start : Option SymbolContexts} {gb gr : ByteArray}
    (ok : startA p pos start = .ok (gb,gr)) :
    gb.size = genericContextCount p ∧ gr.size = refineContextCount p := by
  unfold startA at ok
  split at ok
  · split at ok <;> cases ok
    assumption
  · cases ok
    simp [freshGeneric,MQ.freshContexts_size]

private theorem startH_size {pos : Nat} {start : Option SymbolContexts} {gr : ByteArray}
    (ok : startH p pos start = .ok gr) : gr.size = refineContextCount p := by
  unfold startH at ok
  split at ok
  · split at ok <;> cases ok
    assumption
  · cases ok
    exact MQ.freshContexts_size _

private def runA (p : Params) (r : Reader) (gb gr : ByteArray) :
    DictionaryMeter (ByteArray × ByteArray) :=
  let ints := MQ.freshContexts (IntDecode.intContextsSize p.codeLen)
  let d := MQ.Dec.ofReader r (gr ++ ints)
  let cx := gb.size + gr.size + ints.size + d.cx.size
  if p.huff then reject (.unsupported .symbolDict d.pos 0 2) cx
  else
    let m := meterDictionary p (arithSource p) (arithDictCharges p) arithFinishCharges ⟨d,gb⟩
    wrap m (fun st => (st.gb,st.d.cx.extract 0 (refineContextCount p)))
      (cx + refineContextCount p) 0 0

private def runH (p : Params) (tb : HuffTables) (r : Reader) (gr : ByteArray) :
    DictionaryMeter ByteArray :=
  if p.huff then
    let agg := aggTables p
    let m := meterDictionary p (huffSource p tb agg) (dictHuffCharges p tb agg)
      (huffFinishCharges p tb) ⟨BitReader.ofReader r .symbolDict,gr⟩
    wrap m (·.gr) gr.size (meteredAggCodes p).1 (textTableCells agg)
  else reject (.unsupported .symbolDict ((BitReader.ofReader r .symbolDict).bpos / 8) 0 2) gr.size

/-- Arithmetic body with size-checked context reuse and exact prefix extraction. -/
def meterDictArith (L : Limits) (hd : SymbolDictHeader) (inputs : Array Bitmap)
    (r : Reader) (start : Option SymbolContexts) : DictionaryMeter (ByteArray × ByteArray) :=
  match checkDict L hd inputs.size r.pos with
  | .error e => reject e
  | .ok () =>
    let p := Params.ofHeader hd inputs (some L)
    match startA p r.pos start with
    | .error e => reject e
    | .ok (gb,gr) => runA p r gb gr

/-- Huffman body including Table 17 uniform code construction after the guard. -/
def meterDictHuffman (L : Limits) (hd : SymbolDictHeader) (inputs : Array Bitmap)
    (tb : HuffTables) (r : Reader) (start : Option SymbolContexts) : DictionaryMeter ByteArray :=
  match checkDict L hd inputs.size r.pos with
  | .error e => reject e
  | .ok () =>
    let p := Params.ofHeader hd inputs (some L)
    match startH p r.pos start with
    | .error e => reject e
    | .ok gr => runH p tb r gr

private theorem runA_eq (p : Params) (r : Reader) (gb gr : ByteArray) :
    (runA p r gb gr).out =
      (SymbolDict.decodeArith p
        (MQ.Dec.ofReader r (gr ++ MQ.freshContexts (IntDecode.intContextsSize p.codeLen))) gb).map
        (fun (a,t) => (a,t.gb,t.d.cx.extract 0 (refineContextCount p))) := by
  simp only [runA,SymbolDict.decodeArith]
  split
  · rfl
  · simp only [wrap,meterDictionary_eq]

private theorem runH_eq (p : Params) (tb : HuffTables) (r : Reader) (gr : ByteArray) :
    (runH p tb r gr).out =
      (SymbolDict.decodeHuffman p tb (BitReader.ofReader r .symbolDict) gr).map
        (fun (a,_,cx) => (a,cx)) := by
  simp only [runH,SymbolDict.decodeHuffman]
  split
  · simp only [wrap,meterDictionary_eq]
    cases SymbolDict.decode p (huffSource p tb (aggTables p))
        ⟨BitReader.ofReader r .symbolDict,gr⟩ with
    | error => rfl
    | ok pair => cases pair; rfl
  · rfl

/-- Exact production arithmetic result on any header and incoming contexts. -/
theorem meterDictArith_eq (L : Limits) (hd : SymbolDictHeader) (inputs : Array Bitmap)
    (r : Reader) (start : Option SymbolContexts) :
    (meterDictArith L hd inputs r start).out = SymbolSegment.decodeArith L hd inputs r start := by
  unfold meterDictArith SymbolSegment.decodeArith
  cases checkDict L hd inputs.size r.pos with
  | error => rfl
  | ok =>
    cases start <;> simp only [startA,bind,Except.bind,pure,Except.pure]
    · rw [runA_eq]
      rfl
    · rename_i a
      let p := Params.ofHeader hd inputs (some L)
      by_cases cond : a.gb.size = genericContextCount p ∧ a.gr.size = refineContextCount p
      all_goals unfold p at cond
      · simp only [ite_eq_left cond,runA_eq]; rfl
      · simp only [cond,↓reduceIte]; rfl

/-- Exact production Huffman result including wrong-mode dispatch and bad GR size. -/
theorem meterDictHuffman_eq (L : Limits) (hd : SymbolDictHeader) (inputs : Array Bitmap)
    (tb : HuffTables) (r : Reader) (start : Option SymbolContexts) :
    (meterDictHuffman L hd inputs tb r start).out =
      SymbolSegment.decodeHuffman L hd inputs tb r start := by
  unfold meterDictHuffman SymbolSegment.decodeHuffman
  cases checkDict L hd inputs.size r.pos with
  | error => rfl
  | ok =>
    cases start <;> simp only [startH,bind,Except.bind,pure,Except.pure]
    · rw [runH_eq]
      rfl
    · rename_i a
      let p := Params.ofHeader hd inputs (some L)
      by_cases cond : a.gr.size = refineContextCount p
      all_goals unfold p at cond
      · simp only [cond,↓reduceIte,runH_eq]; rfl
      · simp only [cond,↓reduceIte]; rfl

/-- The returned generic block and extracted refinement prefix have
precisely their header-specific sizes. -/
def DictArithKept (p : Params) (cx : ByteArray × ByteArray) : Prop :=
  cx.1.size = genericContextCount p ∧ cx.2.size = refineContextCount p

/-- All arithmetic paths, including guard rejection, retained-size mismatch
and failure after the integer contexts have been appended. -/
theorem meterDictArith_bound (L : Limits) (hd : SymbolDictHeader) (inputs : Array Bitmap)
    (r : Reader) (start : Option SymbolContexts) (fits : ∀ b ∈ inputs, Fits L b) :
    let p := Params.ofHeader hd inputs (some L)
    DictBodyBound L p (r.stop-r.pos) (DictArithKept p) (meterDictArith L hd inputs r start) := by
  simp only [meterDictArith]
  split
  · exact rejected _ (Nat.zero_le _)
  rename_i check
  split
  · exact rejected _ (Nat.zero_le _)
  rename_i gb gr init
  let p := Params.ofHeader hd inputs (some L)
  obtain ⟨hg,hr⟩ := startA_sizes init
  obtain ⟨size,alloc⟩ := dict_append_bound r check gb gr hg hr
  have small := dict_refine_count p
  simp only [runA]
  split
  · exact rejected _ (Nat.le_trans alloc (Nat.le_add_right ..))
  rename_i flag
  have ar : p.huff = false := Bool.eq_false_iff.mpr flag
  let d := MQ.Dec.ofReader r (gr ++ MQ.freshContexts (IntDecode.intContextsSize p.codeLen))
  have state : ArithDictRetained (contextsSize p) (genericContextCount p) ⟨d,gb⟩ := ⟨size,hg⟩
  obtain ⟨hn,he,ht,_⟩ := (checkDict_iff ..).mp check
  have core := (arithDict_checked check (contextsSize p) (genericContextCount p)).dictionary
    rfl (arithFinish_contract L p ar _ _) (arithDict_export_cap p) state fits hn he ht
  refine wrapped core (Nat.le_max_left ..) (Nat.add_le_add alloc small) (Nat.zero_le _)
    (Nat.zero_le _) ?_
  intro s hs
  refine ⟨hs.2,?_⟩
  dsimp only
  rw [ByteArray.size_extract,hs.1]
  simp [contextsSize,p]

/-- All Huffman paths, including rejected contexts and dictionary guards,
with the original byte extent available to every collective operation. -/
theorem meterDictHuffman_bound (L : Limits) (hd : SymbolDictHeader) (inputs : Array Bitmap)
    (tb : HuffTables) (r : Reader) (start : Option SymbolContexts)
    (fits : ∀ b ∈ inputs, Fits L b) (tables : DictTables L tb) :
    let p := Params.ofHeader hd inputs (some L)
    DictBodyBound L p (r.stop-r.pos) (fun gr : ByteArray => gr.size = refineContextCount p)
      (meterDictHuffman L hd inputs tb r start) := by
  simp only [meterDictHuffman]
  split
  · exact rejected _ (Nat.zero_le _)
  rename_i check
  split
  · exact rejected _ (Nat.zero_le _)
  rename_i gr init
  let p := Params.ofHeader hd inputs (some L)
  have size : gr.size = refineContextCount p := startH_size init
  have alloc : gr.size ≤ dictBodyContexts L :=
    Nat.le_trans (Nat.le_trans (Nat.le_of_eq size) (dict_refine_count p)) (Nat.le_add_left ..)
  simp only [runH]
  split
  · obtain ⟨hn,he,ht,_⟩ := (checkDict_iff ..).mp check
    have core := (dictHuff_checked check tables r.data r.stop gr.size (r.stop-r.pos)).dictionary
      rfl (huffFinish_contract rfl tables (aggTables p) _ _ _ _) (dictHuff_export p tb _)
      (dictHuff_init r gr) fits hn he ht
    exact wrapped core (Nat.le_max_right ..) alloc (meteredAggCodes_eq check).2.1
      (TextTables.aggregate check).storage (fun _ hs => hs.1.2.2.trans size)
  · exact rejected _ alloc

/-- Upper bound on the bytes proposed to the retained-storage guard.
That guard can still reject the dictionary independently. -/
def dictRetainedBytes (L : Limits) := L.maxSymbolsPerDict * maxPacked L + (65536 + 8192)

/-- Both body wrappers return a bounded optional context payload. This
also covers the Huffman convention of an empty GB block. -/
theorem DictResult.retained_bytes {r : Result} (d : DictResult L p r)
    (hd : SymbolDictHeader) (gb gr : ByteArray) (hg : gb.size ≤ 65536)
    (hr : gr.size = refineContextCount p) :
    SymbolDictionary.bytes ⟨r.exported, if hd.flags.ctxRetained then
      some (SymbolSegment.retained hd gb gr) else none⟩ ≤ dictRetainedBytes L := by
  refine Nat.le_trans (d.bytes _) (Nat.add_le_add_left ?_ _)
  cases hd.flags.ctxRetained with
  | false => exact Nat.zero_le _
  | true => exact Nat.add_le_add hg (Nat.le_trans (Nat.le_of_eq hr) (dict_refine_count p))

/-- No source, context or table charges on a failed dictionary count guard,
regardless of retained buffers or lookup table contents. -/
theorem dict_body_reject {e : Error} {r : Reader}
    (bad : checkDict L hd inputs.size r.pos = .error e)
    (tb : HuffTables) (start : Option SymbolContexts) :
    meterDictArith L hd inputs r start = ⟨.error e,4,0,0,0,0⟩ ∧
    meterDictHuffman L hd inputs tb r start = ⟨.error e,4,0,0,0,0⟩ := by
  rw [meterDictArith,meterDictHuffman,bad]
  exact ⟨rfl,rfl⟩

end JBIG2.Resources
