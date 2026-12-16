import JBIG2Spec.Resources.Referred
import JBIG2Spec.Resources.SegmentData

/-!
# Text segment resource composition (7.4.3)

Work includes the header, symbol counting and checked gathering, ordered
selection, symbol-code construction and region decoding. Auxiliary cells
charge ATs, reference projection and append slots (conservatively charged
at the reference work bound), and symbol-code length cells. Index and
lookup construction are included in the symbol-code work meter. The
separate table count measures the complete table set passed to the region
including borrowed tables. Packed requests and contexts are in bytes.
-/

namespace JBIG2.Resources

open Referred (numSymbols symbols tables)
open Huffman (FastTable)

variable {L : Limits} {rs : List Referred} {α : Type}

structure TextSegmentMeter where
  out : Except Error (RegionInfo × Bitmap)
  work : Nat
  cells : Nat
  tables : Nat
  contexts : Nat
  bytes : Nat

/-- A failed stage pays its own cost only. -/
def TextSegmentMeter.step (w c : Nat) (result : Except Error α)
    (next : α → TextSegmentMeter) : TextSegmentMeter :=
  match result with
  | .error e => ⟨.error e,w,c,0,0,0⟩
  | .ok x =>
    let m := next x
    {m with work := w + m.work, cells := c + m.cells}

theorem TextSegmentMeter.step_eq (w c : Nat) (result : Except Error α)
    (next : α → TextSegmentMeter) :
    (step w c result next).out = (do let x ← result; (next x).out) := by
  cases result <;> rfl

def TextSegmentMeter.region (hd : TextRegionHeader) (slots : Nat)
    (m : TextRegionMeter α) : TextSegmentMeter :=
  let out := match m.out with
    | .error e => Except.error e
    | .ok (b,_) => .ok (hd.region,b)
  ⟨out,m.work,0,slots,m.contexts,m.bytes⟩

/-- Huffman path after the first symbol-count guard. The placeholder table
is constructed only after the early bitmap and instance guards pass. -/
def meterTextPayload (L : Limits) (rs : List Referred) (hd : TextRegionHeader)
    (r : Reader) (a : Array Bitmap) (hf : TextHuffFlags) : TextSegmentMeter :=
  let n := numSymbols rs
  .step 1 0 (Text.checkRegion L hd n r.pos) fun _ =>
    let empty := meteredFast []
    let sel := meterTextSelect hf (tables rs) r.pos empty.2
    .step (empty.1 + rs.length + sel.work) rs.length sel.out fun tb =>
      let sc := meteredSymbolCodes n r
      .step sc.work sc.cells sc.out fun (ft,u) =>
        let ts := {tb with symCodes := ft}
        .region hd (textTableCells ts) (meterTextHuffman L hd a ts u)

/-- Arithmetic uses one scalar dispatch for the guarded ceiling-log
calculation. The arithmetic region still checks the derived length. -/
def meterTextSegment (L : Limits) (data : Reader) (rs : List Referred) : TextSegmentMeter :=
  let header := meteredTextHeader data
  .step header.steps header.cells header.out fun (hd,r) =>
    let refs := meterReferred L rs .text r.pos
    .step refs.1 refs.1 refs.2 fun a =>
      match hd.huffFlags with
      | none =>
        let len := Spec.SymbolDict.ceilLog2 (numSymbols rs)
        .step 1 0 (.ok ()) fun _ => .region hd 0 (meterTextRegion L hd a len r)
      | some hf => meterTextPayload L rs hd r a hf

theorem textPayload_eq (L : Limits) (rs : List Referred) (hd : TextRegionHeader)
    (r : Reader) (a : Array Bitmap) (hf : TextHuffFlags) :
    (meterTextPayload L rs hd r a hf).out =
      (do
        Text.checkRegion L hd (numSymbols rs) r.pos
        let tb ← TextSegment.selectTables hf (tables rs) r.pos (FastTable.ofCoded [])
        let (ft,u) ← TextSegment.readSymbolCodes (numSymbols rs) r
        let (b,_) ← Text.decodeRegionHuffman L hd a {tb with symCodes := ft} u
        pure (hd.region,b)) := by
  have empty := (meteredFast_eq (cs := []) (N := 0) (P := 0) (by decide) (by decide)).1
  have codes := (meteredSymbolCodes_eq (Nat.le_refl (numSymbols rs)) r).1
  simp only [meterTextPayload, TextSegmentMeter.step_eq, empty, meterTextSelect_eq, codes,
    ← meterTextHuffman_eq, bind, Except.bind, pure, Except.pure]
  cases Text.checkRegion L hd (numSymbols rs) r.pos with
  | error => rfl
  | ok =>
    cases TextSegment.selectTables hf (tables rs) r.pos (FastTable.ofCoded []) with
    | error => rfl
    | ok tb =>
      cases TextSegment.readSymbolCodes (numSymbols rs) r with
      | error => rfl
      | ok pair =>
        obtain ⟨ft,u⟩ := pair
        dsimp only [TextSegmentMeter.region, TextRegionMeter.huffResult]
        cases (meterTextHuffman L hd a {tb with symCodes := ft} u).out with
        | error => rfl
        | ok pair => cases pair; rfl

/-- Exact error or bitmap, without reference or input assumptions. -/
theorem meterTextSegment_eq (L : Limits) (data : Reader) (rs : List Referred) :
    (meterTextSegment L data rs).out = decodeTextSegment L data rs := by
  simp only [meterTextSegment, TextSegmentMeter.step_eq, (textHeader_bound data).1,
    meterReferred_eq, decodeTextSegment, bind, Except.bind, pure, Except.pure]
  cases parseTextRegionHeader data with
  | error => rfl
  | ok pair =>
    obtain ⟨hd,r⟩ := pair
    dsimp only
    cases L.check .symbolsTotal (numSymbols rs) .text r.pos with
    | error => rfl
    | ok =>
      cases hd.huffFlags with
      | some hf => exact textPayload_eq ..
      | none =>
        dsimp only [TextSegmentMeter.region]
        rw [meterTextRegion_eq]
        cases Text.decodeRegion L hd (symbols rs) (Spec.SymbolDict.ceilLog2 (numSymbols rs)) r with
        | error => rfl
        | ok pair => cases pair; rfl

def textTableBudget (L : Limits) :=
  8 * (4096 + 257 * textLines L) + 4096 + 65 * L.maxSymbolsTotal

/-- Common postcondition through every stage, including unsuccessful paths. -/
structure TextSegmentBound (L : Limits) (w c : Nat) (m : TextSegmentMeter) : Prop where
  work : m.work ≤ w
  cells : m.cells ≤ c
  tables : m.tables ≤ textTableBudget L
  contexts : m.contexts ≤ maxTextContexts L
  bytes : m.bytes ≤ (L.maxTextInstances + 1) * maxPacked L
  post : ∀ ri b, m.out = .ok (ri,b) →
    b.width = ri.width ∧ b.height = ri.height ∧
    b.data.size = packed ri.width ri.height ∧ Fits L b

theorem TextSegmentBound.step {result : Except Error α} {next : α → TextSegmentMeter}
    {w c n m z t : Nat} (work : w ≤ n) (cells : c ≤ m)
    (post : ∀ x, result = .ok x → TextSegmentBound L z t (next x)) :
    TextSegmentBound L (n+z) (m+t) (.step w c result next) := by
  cases result with
  | error =>
    exact ⟨Nat.le_trans work (Nat.le_add_right ..), Nat.le_trans cells (Nat.le_add_right ..),
      Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, fun _ _ e => by cases e⟩
  | ok x =>
    have h := post x rfl
    exact ⟨Nat.add_le_add work h.work, Nat.add_le_add cells h.cells, h.tables, h.contexts,
      h.bytes, h.post⟩

theorem TextSegmentBound.region {hd : TextRegionHeader} {cap : TextCap} {checks cx slots : Nat}
    {inv : Nat → α → Prop} {m : TextRegionMeter α}
    (bound : TextRegionBound L hd cap checks cx inv m)
    (contexts : cx ≤ maxTextContexts L) (tab : slots ≤ textTableBudget L) :
    TextSegmentBound L (checks + 1 + cx + textRegionWork L cap) 0 (.region hd slots m) := by
  refine ⟨bound.work, Nat.le_refl _, tab, Nat.le_trans bound.contexts contexts, bound.bytes, ?_⟩
  intro ri b ok
  simp only [TextSegmentMeter.region] at ok
  split at ok
  · cases ok
  · rename_i ib u eq
    cases ok
    obtain ⟨w,h,bytes,f,_⟩ := bound.post _ u eq
    exact ⟨w,h,bytes,f⟩

theorem TextSegmentBound.weaken {m : TextSegmentMeter} {w c w' c' : Nat}
    (h : TextSegmentBound L w c m) (hw : w ≤ w') (hc : c ≤ c') :
    TextSegmentBound L w' c' m :=
  ⟨Nat.le_trans h.work hw, Nat.le_trans h.cells hc, h.tables, h.contexts, h.bytes, h.post⟩

def textPayloadWork (L : Limits) : Nat :=
  1 + ((1 + L.maxReferredSegments + selectorBudget L 8) +
    (symbolCodesBudget L.maxSymbolsTotal +
      (1 + 1 + 8192 + textRegionWork L (huffTextCap L))))

def textPayloadCells (L : Limits) : Nat :=
  0 + (L.maxReferredSegments + ((70 + 3 * L.maxSymbolsTotal) + 0))

/-- Selection, SBSYMCODES construction and Huffman decoding. The region
meter includes the repeated common guard on the actual symbol array. -/
theorem textPayload_bound (refs : ReferredInputs L rs) {hd : TextRegionHeader}
    (strips : hd.flags.logStrips ≤ 3) {r : Reader}
    (guarded : L.check .symbolsTotal (numSymbols rs) .text r.pos = .ok ())
    {a : Array Bitmap} (fit : ∀ b ∈ a, Fits L b) (hf : TextHuffFlags) :
    TextSegmentBound L (textPayloadWork L) (textPayloadCells L)
      (meterTextPayload L rs hd r a hf) := by
  unfold meterTextPayload textPayloadWork textPayloadCells
  apply TextSegmentBound.step (Nat.le_refl _) (Nat.le_refl _)
  intro _ _
  have empty : (meteredFast []).1 ≤ 1 := by decide
  obtain ⟨sw,post⟩ := refs.textSelect hf r.pos (meteredFast []).2
  apply TextSegmentBound.step (Nat.add_le_add (Nat.add_le_add empty refs.count) sw) refs.count
  intro tb selected
  obtain ⟨eq,w,c,valid⟩ := text_symbol_codes guarded r
  apply TextSegmentBound.step w c
  rintro ⟨ft,u⟩ ok
  have tables := post tb selected ft (valid ft u (eq.symm.trans ok))
  exact .region (meterTextHuffman_bounds hd fit tables strips u)
    (Nat.le_add_right ..) tables.storage

def textArithWork (L : Limits) : Nat :=
  1 + (3 + 1 + maxTextContexts L + textRegionWork L (arithTextCap L))

def textSegmentWork (L : Limits) : Nat :=
  7 + (referredBudget L + max (textArithWork L) (textPayloadWork L))

def textSegmentCells (L : Limits) : Nat :=
  2 + (referredBudget L + textPayloadCells L)

/-- No assumptions on the input reader, the number of complete fields,
header validity or coder. Only stored references need the store invariant. -/
theorem meterTextSegment_bound (refs : ReferredInputs L rs) (data : Reader) :
    TextSegmentBound L (textSegmentWork L) (textSegmentCells L) (meterTextSegment L data rs) := by
  obtain ⟨header,w,c⟩ := textHeader_bound data
  unfold meterTextSegment textSegmentWork textSegmentCells
  apply TextSegmentBound.step w c
  rintro ⟨hd,r⟩ parsed
  have flags := (parseTextRegionHeader_spec (header.symm.trans parsed)).2.1
  have strips : hd.flags.logStrips ≤ 3 := Nat.le_of_lt_succ flags.1
  obtain ⟨count,_,post⟩ := refs.meter .text r.pos
  apply TextSegmentBound.step count count
  intro a gathered
  obtain ⟨guarded,_,_,_,fit⟩ := post a gathered
  cases hd.huffFlags with
  | none =>
    apply TextSegmentBound.weaken (w := textArithWork L) (c := 0 + 0) _ (Nat.le_max_left ..)
      (Nat.zero_le _)
    unfold textArithWork
    apply TextSegmentBound.step (Nat.le_refl _) (Nat.le_refl _)
    intro _ _
    exact .region (meterTextRegion_bounds L hd fit _ r) (Nat.le_refl _) (Nat.zero_le _)
  | some hf =>
    exact (textPayload_bound refs strips guarded fit hf).weaken (Nat.le_max_right ..)
      (Nat.le_refl _)

/-- Successful production results have the declared shape and a bounded
packed buffer, including when the caller uses an intermediate text region. -/
theorem text_segment_ok {data : Reader} {ri : RegionInfo} {b : Bitmap}
    (refs : ReferredInputs L rs) (ok : decodeTextSegment L data rs = .ok (ri,b)) :
    b.width = ri.width ∧ b.height = ri.height ∧
    b.data.size = packed ri.width ri.height ∧ Fits L b ∧ b.data.size ≤ maxPacked L := by
  rw [← meterTextSegment_eq] at ok
  obtain ⟨w,h,bytes,fit⟩ := (meterTextSegment_bound refs data).post ri b ok
  exact ⟨w,h,bytes,fit,fit.bytes⟩

end JBIG2.Resources
