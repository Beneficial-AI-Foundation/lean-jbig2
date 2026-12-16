import JBIG2Spec.Resources.Dictionary
import JBIG2Spec.Resources.SegmentData

/-!
# Symbol dictionary segment resources (Plan §4 S3, T.88 7.4.2)

Compose parsing, ordered reference gathering, context reuse, Huffman
selection, the two dictionary bodies and retention. Work includes an
extra projection for the last referred dictionary and both AT comparisons.
Even arbitrary old AT lists can be compared within the new header lengths.
Cells count header, reference and symbol slots. Lookup storage includes the
four selected tables and the aggregate tables. Packed requests, entropy
contexts and the proposed retained charge are distinct quantities.
-/

namespace JBIG2.Resources
open Referred (dicts tables symbols numSymbols)
open SymbolDict (Params genericContextCount refineContextCount)
open SymbolSegment (startContexts retained sameParams)

variable {L : Limits} {rs : List Referred} {data r : Reader} {hd : SymbolDictHeader}
  {α : Type}

/-- Meter the last-element traversal, preserving order and duplicates. -/
def meterLastDict : List SymbolDictionary → Nat × Option SymbolDictionary
  | [] => (0,none)
  | [d] => (1,some d)
  | _::d::ds =>
    let m := meterLastDict (d::ds)
    (m.1+1,m.2)

/-- The last lookup visits each projected dictionary once. -/
theorem meterLastDict_eq (ds : List SymbolDictionary) :
    meterLastDict ds = (ds.length,ds.getLast?) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    cases ds with
    | nil => rfl
    | cons => rw [meterLastDict,ih]; rfl

private def compareAT : List ATPixel → List ATPixel → Nat × Bool
  | [], [] => (1,true)
  | [], _::_ | _::_, [] => (1,false)
  | a::as, b::bs =>
    if a == b then
      let t := compareAT as bs
      (t.1+1,t.2)
    else (1,false)

private theorem compareAT_bound (xs ys : List ATPixel) :
    (compareAT xs ys).2 = (xs == ys) ∧ (compareAT xs ys).1 ≤ ys.length + 1 := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [compareAT]
  | cons a xs ih =>
    cases ys with
    | nil => simp [compareAT]
    | cons b ys =>
      rw [compareAT,List.cons_beq_cons]
      cases a == b <;> simp [ih]

/-- When reuse is requested, charge the traversal and conservatively
charge both AT comparisons on reaching retained data, even if a flag
mismatch would short-circuit. -/
def meterStartContexts (hd : SymbolDictHeader) (ds : List SymbolDictionary) (off : Nat) :
    Nat × Except Error (Option SymbolContexts) :=
  if !hd.flags.ctxUsed then (1,.ok none)
  else
    let last := meterLastDict ds
    let cost := 1 + last.1
    match last.2 with
    | none => (cost,.error (.malformed .symbolDict off 0 21))
    | some d =>
      match d.contexts with
      | none => (cost,.error (.malformed .symbolDict off 1 21))
      | some cx =>
        let ats := compareAT cx.atPixels hd.atPixels
        let rats := compareAT cx.rAtPixels hd.refAtPixels
        let out := if cx.huff == hd.flags.huff && cx.refAgg == hd.flags.refAgg &&
            cx.template == hd.flags.template && cx.rTemplate == hd.flags.rTemplate &&
            ats.2 && rats.2 then Except.ok (some cx)
          else .error (.malformed .symbolDict off 0 22)
        (cost+1+ats.1+rats.1,out)

/-- Exact context-use errors including missing dictionary, missing
contexts and mismatched parameters. -/
theorem meterStartContexts_eq (hd : SymbolDictHeader) (ds : List SymbolDictionary) (off : Nat) :
    (meterStartContexts hd ds off).2 = startContexts hd ds off ∧
    (meterStartContexts hd ds off).1 ≤
      ds.length + 4 + hd.atPixels.length + hd.refAtPixels.length := by
  simp only [meterStartContexts,startContexts,meterLastDict_eq]
  split
  · exact ⟨rfl,by dsimp only; omega⟩
  cases ds.getLast? with
  | none => exact ⟨rfl,by dsimp only; omega⟩
  | some d =>
    obtain ⟨xs,ctx⟩ := d
    cases ctx with
    | none => exact ⟨rfl,by dsimp only; omega⟩
    | some cx =>
      obtain ⟨a,b⟩ := compareAT_bound cx.atPixels hd.atPixels
      obtain ⟨q,t⟩ := compareAT_bound cx.rAtPixels hd.refAtPixels
      simp only [a,q,sameParams]
      exact ⟨rfl,by omega⟩

/-- Work is monotone in the reader extent used for collective MMR. -/
theorem dictBodyWork_mono (L : Limits) {a b : Nat} (ab : a ≤ b) :
    dictBodyWork L a ≤ dictBodyWork L b := by
  apply Nat.add_le_add_left
  refine Nat.max_le.mpr ⟨Nat.le_max_left ..,Nat.le_trans ?_ (Nat.le_max_right ..)⟩
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_left
  apply Nat.add_le_add_left
  apply Nat.add_le_add_left
  apply Nat.add_le_add_right
  apply Nat.add_le_add
  · exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ab)) _
  · exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ ab) _) _)

/-- Segment costs through success or the first error. -/
structure SymbolSegmentMeter where
  out : Except Error SymbolDictionary
  work : Nat
  cells : Nat
  tables : Nat
  contexts : Nat
  bytes : Nat

/-- A failing stage suppresses all later charges. -/
def SymbolSegmentMeter.step (w c : Nat) (x : Except Error α)
    (next : α → SymbolSegmentMeter) : SymbolSegmentMeter :=
  match x with
  | .error e => ⟨.error e,w,c,0,0,0⟩
  | .ok a =>
    let m := next a
    {m with work := w + m.work, cells := c + m.cells}

private theorem step_eq (w c : Nat) (x : Except Error α) (next : α → SymbolSegmentMeter) :
    (SymbolSegmentMeter.step w c x next).out = (do let a ← x; (next a).out) := by
  cases x <;> rfl

private def selectedCells (tb : SymbolDict.HuffTables) :=
  fastCells tb.dh + fastCells tb.dw + fastCells tb.bmSize + fastCells tb.aggInst

private def packDict (hd : SymbolDictHeader) (bs : Array Bitmap) (gb gr : ByteArray) :
    SymbolDictionary :=
  ⟨bs,if hd.flags.ctxRetained then some (retained hd gb gr) else none⟩

private def body (hd : SymbolDictHeader) (extra : Nat) (m : DictionaryMeter α)
    (blocks : α → ByteArray × ByteArray) : SymbolSegmentMeter :=
  let out := m.out.map fun (res,u) =>
    let pair := blocks u
    packDict hd res.exported pair.1 pair.2
  ⟨out,m.work,m.slots,extra + m.cells,m.contexts,m.bytes⟩

private def payload (L : Limits) (rs : List Referred) (hd : SymbolDictHeader)
    (r : Reader) (off : Nat) (a : Array Bitmap) (start : Option SymbolContexts) : SymbolSegmentMeter :=
  if hd.flags.huff then
    let sel := meterDictSelect hd.flags (tables rs) off
    .step (rs.length + sel.work) rs.length sel.out fun tb =>
      body hd (selectedCells tb) (meterDictHuffman L hd a tb r start) (fun gr => (.empty,gr))
  else body hd 0 (meterDictArith L hd a r start) id

/-- Charge the extra dictionary projection before the input symbol count
guard, and the table projection only after successful context selection. -/
def meterSymbolSegment (L : Limits) (data : Reader) (rs : List Referred) : SymbolSegmentMeter :=
  let head := meteredSymbolHeader data
  .step head.steps head.cells head.out fun (hd,r) =>
    let fl := hd.flags
    if fl.huff && !fl.refAgg && (fl.ctxUsed || fl.ctxRetained) then
      ⟨.error (.malformed .symbolDict data.pos (if fl.ctxUsed then 0 else 1) 23),1,0,0,0,0⟩
    else
      let refs := meterReferred L rs .symbolDict r.pos
      .step (1 + rs.length + refs.1) (rs.length + refs.1) refs.2 fun a =>
        let ctx := meterStartContexts hd (dicts rs) data.pos
        .step ctx.1 0 ctx.2 (payload L rs hd r data.pos a)

/-- Exact agreement with the segment decoder, without validity assumptions. -/
theorem meterSymbolSegment_eq (L : Limits) (data : Reader) (rs : List Referred) :
    (meterSymbolSegment L data rs).out = decodeSymbolSegment L data rs := by
  simp only [meterSymbolSegment,step_eq,(symbolHeader_bound data).1,decodeSymbolSegment,
    bind,Except.bind,pure,Except.pure]
  cases parseSymbolDictHeader data with
  | error => rfl
  | ok pair =>
    obtain ⟨hd,r⟩ := pair
    dsimp only
    by_cases bad : (hd.flags.huff && !hd.flags.refAgg &&
        (hd.flags.ctxUsed || hd.flags.ctxRetained)) = true
    · simp only [bad,↓reduceIte]; rfl
    simp only [bad,meterReferred_eq,(meterStartContexts_eq ..).1,
      bind,Except.bind,pure,Except.pure]
    cases L.check .symbolsTotal (numSymbols rs) .symbolDict r.pos with
    | error => rfl
    | ok =>
      dsimp only
      cases startContexts hd (dicts rs) data.pos with
      | error => rfl
      | ok start =>
        simp only [SymbolSegmentMeter.step,payload]
        cases hd.flags.huff with
        | false =>
          simp only [Bool.false_eq_true,↓reduceIte,body,meterDictArith_eq]
          rfl
        | true =>
          simp only [↓reduceIte,meterDictSelect_eq,body,meterDictHuffman_eq]
          cases SymbolSegment.selectTables hd.flags (tables rs) data.pos <;> rfl

/-- Successful dictionaries are suitable for subsequent reference gathering.
The parsed header determines the exact optional retained blocks. -/
structure SymbolOutput (L : Limits) (data : Reader) (d : SymbolDictionary) : Prop where
  total : d.symbols.size ≤ L.maxSymbolsTotal
  count : d.symbols.size ≤ L.maxSymbolsPerDict
  fits : ∀ b ∈ d.symbols, Fits L b
  bytes : d.bytes ≤ dictRetainedBytes L
  shape : ∃ hd r, ∃ gb gr : ByteArray, parseSymbolDictHeader data = .ok (hd,r) ∧
    d.symbols.size = hd.numExSyms ∧
    gb.size = (if hd.flags.huff then 0 else genericContextCount (Params.ofHeader hd #[] (some L))) ∧
    gr.size = refineContextCount (Params.ofHeader hd #[] (some L)) ∧
    d.contexts = if hd.flags.ctxRetained then some (retained hd gb gr) else none

/-- Lookup storage for selected dictionary and aggregate text tables. -/
def symbolTableCells (L : Limits) := 4 * (4096 + 257 * textLines L) + dictBodyCells L

/-- Bounds apply equally to malformed inputs and successful dictionaries. -/
structure SymbolSegmentBound (L : Limits) (data : Reader) (w c : Nat) (m : SymbolSegmentMeter) :
    Prop where
  work : m.work ≤ w
  cells : m.cells ≤ c
  tables : m.tables ≤ symbolTableCells L
  contexts : m.contexts ≤ dictBodyContexts L
  bytes : m.bytes ≤ dictCoreBytes L
  post : ∀ d, m.out = .ok d → SymbolOutput L data d

private theorem step_bound {result : Except Error α} {next : α → SymbolSegmentMeter}
    {w c n m z t : Nat} (work : w ≤ n) (cells : c ≤ m)
    (post : ∀ x, result = .ok x → SymbolSegmentBound L data z t (next x)) :
    SymbolSegmentBound L data (n+z) (m+t) (.step w c result next) := by
  cases result with
  | error =>
    exact ⟨Nat.le_trans work (Nat.le_add_right ..), Nat.le_trans cells (Nat.le_add_right ..),
      Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, fun _ e => by cases e⟩
  | ok x =>
    have h := post x rfl
    exact ⟨Nat.add_le_add work h.work, Nat.add_le_add cells h.cells, h.tables, h.contexts,
      h.bytes, h.post⟩

private theorem body_bound {a : Array Bitmap} {keep : α → Prop} {m : DictionaryMeter α}
    {extra : Nat} {blocks : α → ByteArray × ByteArray}
    (parsed : parseSymbolDictHeader data = .ok (hd,r))
    (bound : DictBodyBound L (Params.ofHeader hd a (some L)) (r.stop-r.pos) keep m)
    (tab : extra ≤ 4 * (4096 + 257 * textLines L))
    (sizes : ∀ u, keep u →
      (blocks u).1.size = (if hd.flags.huff then 0 else
        genericContextCount (Params.ofHeader hd a (some L))) ∧
      (blocks u).2.size = refineContextCount (Params.ofHeader hd a (some L))) :
    SymbolSegmentBound L data (dictBodyWork L (data.stop-data.pos)) (dictCoreSlots L)
      (body hd extra m blocks) := by
  have adv := (parseSymbolDictHeader_spec parsed).1
  refine ⟨Nat.le_trans bound.work (dictBodyWork_mono L ?_),bound.slots,
    Nat.add_le_add tab bound.cells,bound.contexts,bound.bytes,?_⟩
  · rw [adv.1,adv.2.1]; omega
  intro d ok
  simp only [body,Except.map] at ok
  split at ok
  · cases ok
  · rename_i pair good
    obtain ⟨res,u⟩ := pair
    cases ok
    obtain ⟨out,yes⟩ := bound.post _ _ good
    obtain ⟨gb,gr⟩ := sizes u yes
    refine ⟨out.total,out.count,out.fits,out.retained_bytes hd _ _ ?_ gr,
      hd,r,_,_,parsed,out.exported,gb,gr,rfl⟩
    rw [gb]
    split
    · exact Nat.zero_le _
    · exact dict_generic_count _

private theorem payload_bound {a : Array Bitmap} (refs : ReferredInputs L rs)
    (parsed : parseSymbolDictHeader data = .ok (hd,r))
    (fits : ∀ b ∈ a, Fits L b) (start : Option SymbolContexts) :
    SymbolSegmentBound L data
      ((L.maxReferredSegments + selectorBudget L 4) + dictBodyWork L (data.stop-data.pos))
      (L.maxReferredSegments + dictCoreSlots L) (payload L rs hd r data.pos a start) := by
  unfold payload
  split
  · rename_i flag
    obtain ⟨sw,post⟩ := refs.dictSelect hd.flags data.pos
    apply step_bound (Nat.add_le_add refs.count sw) refs.count
    intro tb selected
    have tables := post tb selected
    apply body_bound parsed (meterDictHuffman_bound L hd a tb r start fits tables)
    · have dh := FastBound.cells tables.dh
      have dw := FastBound.cells tables.dw
      have bm := FastBound.cells tables.bmSize
      have ai := FastBound.cells tables.aggInst
      unfold selectedCells
      omega
    · intro u hu
      exact ⟨by rw [ite_eq_left flag]; rfl,hu⟩
  · rename_i flag
    have b := body_bound (blocks := id) parsed (meterDictArith_bound L hd a r start fits)
      (Nat.zero_le _) (fun u hu => ⟨by rw [ite_eq_right flag]; exact hu.1,hu.2⟩)
    exact ⟨Nat.le_trans b.work (Nat.le_add_left ..),Nat.le_trans b.cells (Nat.le_add_left ..),
      b.tables,b.contexts,b.bytes,b.post⟩

/-- Work through reference selection, context reuse and the dictionary body. -/
def symbolSegmentWork (L : Limits) (extent : Nat) :=
  12 + ((1 + L.maxReferredSegments + referredBudget L) +
    ((L.maxReferredSegments + 4 + 4 + 2) +
      ((L.maxReferredSegments + selectorBudget L 4) + dictBodyWork L extent)))

/-- Replace the actual payload extent by its enclosing segment budget. -/
theorem symbolSegmentWork_mono (L : Limits) {n m : Nat} (h : n ≤ m) :
    symbolSegmentWork L n ≤ symbolSegmentWork L m := by
  unfold symbolSegmentWork
  apply Nat.add_le_add_left
  apply Nat.add_le_add_left
  apply Nat.add_le_add_left
  exact Nat.add_le_add_left (dictBodyWork_mono L h) _

/-- Header AT cells, reference lists, gathered inputs and dictionary slots. -/
def symbolSegmentCells (L : Limits) :=
  6 + ((L.maxReferredSegments + referredBudget L) +
    (0 + (L.maxReferredSegments + dictCoreSlots L)))

/-- Full symbol segment bound, including failures. Only referred dictionary
sizes, bitmap bounds, table bounds and the reference count are assumed. -/
theorem meterSymbolSegment_bound (refs : ReferredInputs L rs) (data : Reader) :
    SymbolSegmentBound L data (symbolSegmentWork L (data.stop-data.pos)) (symbolSegmentCells L)
      (meterSymbolSegment L data rs) := by
  obtain ⟨eq,w,c⟩ := symbolHeader_bound data
  unfold meterSymbolSegment symbolSegmentWork symbolSegmentCells
  apply step_bound w c
  rintro ⟨hd,r⟩ good
  have parsed := eq.symm.trans good
  dsimp only
  split
  · exact ⟨Nat.le_trans (Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..))
      (Nat.le_add_right ..),Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,
      fun _ e => by cases e⟩
  obtain ⟨work,_,ok⟩ := refs.meter .symbolDict r.pos
  apply step_bound (Nat.add_le_add (Nat.add_le_add_left refs.count 1) work)
    (Nat.add_le_add refs.count work)
  intro a ha
  obtain ⟨_,_,_,_,fits⟩ := ok a ha
  have le := (meterStartContexts_eq hd (dicts rs) data.pos).2
  apply step_bound (Nat.le_trans le ?_) (Nat.le_refl _)
  · intro start _
    exact payload_bound refs parsed fits start
  · obtain ⟨_,_,ats,_,rats,_⟩ := parseSymbolDictHeader_spec parsed
    have cap : hd.flags.atCount ≤ 4 := by
      unfold SymbolDictFlags.atCount; repeat' first | split | decide
    have ref : hd.flags.refAtCount ≤ 2 := by unfold SymbolDictFlags.refAtCount; split <;> decide
    rw [ats,rats]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right refs.dicts.1 _) cap) ref

/-- Every production success can be stored with a bounded byte charge. -/
theorem symbol_segment_ok {d : SymbolDictionary} (refs : ReferredInputs L rs)
    (ok : decodeSymbolSegment L data rs = .ok d) : SymbolOutput L data d := by
  rw [← meterSymbolSegment_eq] at ok
  exact (meterSymbolSegment_bound refs data).post d ok

end JBIG2.Resources
