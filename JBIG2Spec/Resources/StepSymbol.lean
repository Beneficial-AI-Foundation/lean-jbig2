import JBIG2Spec.Resources.Step
import JBIG2Spec.Resources.TextSegment

/-!
# Dictionary, text and code-table control branches (Plan §4 S3, T.88 7.4.2,
7.4.3 and 7.4.13)

Use the limits already adjusted for the current segment. Every bind stops
at the production diagnostic. Count the segment meter's work again in the
allocation allowance to cover temporary Huffman construction, including
assignment failures. Keep line cells, table slots, entropy contexts and
packed requests as separate additional charges. The store and page
operations use their own meters after the decoder returns.
-/

namespace JBIG2.Resources

open Control

variable {L : Limits} {st : State} {i : Nat} {n : Node} {rs : List Referred}

private def dictStage (L : Limits) (r : Reader) (rs : List Referred) :
    StepMeter SymbolDictionary :=
  let m := meterSymbolSegment L r rs
  ⟨m.out,m.work,m.work + m.cells + m.tables + m.contexts + m.bytes⟩

private def dictCap (L : Limits) (bytes : Nat) :=
  let work := symbolSegmentWork L bytes
  work + (work + symbolSegmentCells L + symbolTableCells L + dictBodyContexts L + dictCoreBytes L)

private theorem dictStage_bound (refs : ReferredInputs L rs) (r : Reader) :
    StageBound (dictStage L r rs) (decodeSymbolSegment L r rs)
      (dictCap L r.remaining) (StoredDict L) := by
  have h := meterSymbolSegment_bound refs r
  exact ⟨meterSymbolSegment_eq ..,Nat.add_le_add h.work (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add h.work h.cells) h.tables) h.contexts) h.bytes),
    fun _ ok => (symbol_segment_ok refs ok).stored⟩

/-- Dictionary branch after dataReader, with the shared input lookup. -/
def symbolBranch (L : Limits) (opt : DecodeOptions) (st : State) (i : Nat) (n : Node)
    (r : Reader) : Except Error Next := do
  let refs ← referredInputs st n
  let d ← fast.symbolDict L r refs
  pure (.cont (← st.put L i (pageOf n) (.dict d) (keeps opt n) n.seg.dataStart))

/-- The put meter only runs on success of both lookup and decoding. -/
def mSymbolBranch (L : Limits) (opt : DecodeOptions) (st : State) (i : Nat) (n : Node)
    (r : Reader) : StepMeter Next :=
  (mInputs st n).bind fun refs =>
    (dictStage L r refs).bind fun d => mPut L opt st i n (.dict d)

/-- Includes the collective MMR credit for the payload extent. -/
def symbolBranchBudget : BranchBudget := fun L _ bytes =>
  inputsCap L + (dictCap L bytes + putCap L)

/-- Full dictionary branch including context reuse, both backends and
retention rejection. -/
theorem StateInv.mSymbolBranch (h : StateInv L i st) (opt : DecodeOptions) (r : Reader)
    (count : n.refs.length ≤ L.maxReferredSegments) :
    BranchBound L i (Resources.mSymbolBranch L opt st i n r) (symbolBranch L opt st i n r)
      (symbolBranchBudget L i r.remaining) := by
  unfold Resources.mSymbolBranch symbolBranch symbolBranchBudget
  apply (h.mInputs count).bind
  intro refs valid
  apply (dictStage_bound valid r).bind
  intro d hd
  exact h.mPut opt n hd

private def textStage (L : Limits) (r : Reader) (rs : List Referred) :
    StepMeter (RegionInfo × Bitmap) :=
  let m := meterTextSegment L r rs
  ⟨m.out,m.work,m.work + m.cells + m.tables + m.contexts + m.bytes⟩

private def textCap (L : Limits) :=
  textSegmentWork L + (textSegmentWork L + textSegmentCells L + textTableBudget L +
    maxTextContexts L + (L.maxTextInstances + 1) * maxPacked L)

private theorem textStage_bound (refs : ReferredInputs L rs) (r : Reader) :
    StageBound (textStage L r rs) (decodeTextSegment L r rs) (textCap L) (RegionOK L) := by
  have h := meterTextSegment_bound refs r
  refine ⟨meterTextSegment_eq ..,Nat.add_le_add h.work (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add h.work h.cells) h.tables) h.contexts) h.bytes),?_⟩
  rintro ⟨ri,b⟩ ok
  obtain ⟨w,height,_,fits,_⟩ := text_segment_ok refs ok
  exact ⟨w,height,fits⟩

/-- Text branch for intermediate, immediate and immediate lossless nodes. -/
def textBranch (L : Limits) (opt : DecodeOptions) (st : State) (i : Nat) (n : Node)
    (r : Reader) : Except Error Next := do
  let ps ← openPage st n
  let refs ← referredInputs st n
  let (ri,b) ← fast.text L r refs
  if n.type == .intermediateText then
    pure (.cont (← st.put L i (pageOf n) (.region ri b) (keeps opt n) n.seg.dataStart))
  else
    let ps ← fast.placeRegion ps ri b n.seg.dataStart opt.lenientOp
    pure (.cont (← updatePage L st n ps n.seg.dataStart))

/-- Lookup the open page even on the intermediate branch, as in Control.step. -/
def mTextBranch (L : Limits) (opt : DecodeOptions) (st : State) (i : Nat) (n : Node)
    (r : Reader) : StepMeter Next :=
  (mOpen st n).bind fun ps =>
    (mInputs st n).bind fun refs =>
      (textStage L r refs).bind fun x =>
        (mRegion L opt st i n ps (n.type == .intermediateText) opt.lenientOp x).charge 1 0

/-- Reserve for the more expensive of insertion and placement with page update. -/
def textBranchBudget : BranchBudget := fun L _ _ =>
  1 + (inputsCap L + (textCap L + (1 + regionCap L)))

/-- The page lookup precedes the reference lookup and all decoder guards. -/
theorem StateInv.mTextBranch (h : StateInv L i st) (opt : DecodeOptions) (r : Reader)
    (count : n.refs.length ≤ L.maxReferredSegments) :
    BranchBound L i (Resources.mTextBranch L opt st i n r) (textBranch L opt st i n r)
      (textBranchBudget L i r.remaining) := by
  unfold Resources.mTextBranch textBranch textBranchBudget
  apply (h.mOpen n).bind
  intro ps page
  apply (h.mInputs count).bind
  intro refs valid
  apply (textStage_bound valid r).bind
  rintro ⟨ri,b⟩ result
  exact (h.mRegion opt n page (n.type == .intermediateText) opt.lenientOp result).charge
    (Nat.le_refl 1)

private def tableStage (L : Limits) (r : Reader) :
    StepMeter (Spec.Huffman.Table × Huffman.FastTable × Reader) :=
  let m := meteredCodeTable L r
  ⟨m.out,m.work,m.cells + m.work⟩

private def tableCap (L : Limits) :=
  let work := codeTableBudget L.maxHuffmanLines
  work + (3 * L.maxHuffmanLines + work)

private theorem tableStage_bound (L : Limits) (r : Reader) :
    StageBound (tableStage L r) (Huffman.parseCodeTable L r) (tableCap L)
      (fun x => StoredOK L (.table x.1 x.2.1)) := by
  obtain ⟨eq,w,c,_⟩ := meteredCodeTable_eq L r
  refine ⟨eq,Nat.add_le_add w (Nat.add_le_add c w),?_⟩
  rintro ⟨t,ft,s⟩ ok
  exact stored_table ok

/-- Code-table parsing and insertion of both table representations. -/
def tablesBranch (L : Limits) (opt : DecodeOptions) (st : State) (i : Nat) (n : Node)
    (r : Reader) : Except Error Next := do
  let (t,ft,_) ← fast.parseCodeTable L r
  pure (.cont (← st.put L i (pageOf n) (.table t ft) (keeps opt n) n.seg.dataStart))

/-- The code-table branch requires neither page nor reference lookup. -/
def mTablesBranch (L : Limits) (opt : DecodeOptions) (st : State) (i : Nat) (n : Node)
    (r : Reader) : StepMeter Next :=
  (tableStage L r).bind fun (t,ft,_) => mPut L opt st i n (.table t ft)

/-- Count parser and lookup-table construction even though Stored.bytes
charges no packed bitmap bytes for a code table. -/
def tablesBranchBudget : BranchBudget := fun L _ _ => tableCap L + putCap L

/-- Includes truncated lines, invalid code assignment and retention errors. -/
theorem StateInv.mTablesBranch (h : StateInv L i st) (opt : DecodeOptions) (n : Node)
    (r : Reader) :
    BranchBound L i (Resources.mTablesBranch L opt st i n r) (tablesBranch L opt st i n r)
      (tablesBranchBudget L i r.remaining) := by
  unfold Resources.mTablesBranch tablesBranch tablesBranchBudget
  apply (tableStage_bound L r).bind
  rintro ⟨t,ft,s⟩ ok
  exact h.mPut opt n ok

end JBIG2.Resources
