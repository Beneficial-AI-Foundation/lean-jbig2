import JBIG2Spec.Resources.Store
import JBIG2Spec.Resources.Symbols
import JBIG2Spec.Resources.Patterns

/-!
# Retained results and reference lookup (Plan §4 S3, T.88 7.2.4, 7.4 and 8.2)

Track storage bounds independent of the current segment's work cap. Lookups
are read-only even on error. Count logical map accesses and list visits,
including the full zip before the first failing reference and room for
the mapM accumulator and its reversal. An intermediate region used for
refinement is released separately, only after a successful decode.
-/

namespace JBIG2.Resources

open Control
open SymbolDict (Params genericContextCount refineContextCount)

variable {L : Limits} {n : Nat} {st : State} {s : Stored}

/-- Export and context bounds retained between symbol segments. The header
witness gives exact block sizes without preserving the input reader. -/
structure StoredDict (L : Limits) (d : SymbolDictionary) : Prop where
  total : d.symbols.size ≤ L.maxSymbolsTotal
  count : d.symbols.size ≤ L.maxSymbolsPerDict
  fits : ∀ b ∈ d.symbols, Fits L b
  bytes : d.bytes ≤ dictRetainedBytes L
  shape : ∃ hd : SymbolDictHeader, ∃ gb gr : ByteArray,
    d.symbols.size = hd.numExSyms ∧ hd.atPixels.length ≤ 4 ∧ hd.refAtPixels.length ≤ 2 ∧
    gb.size = (if hd.flags.huff then 0 else genericContextCount (Params.ofHeader hd #[] none)) ∧
    gr.size = refineContextCount (Params.ofHeader hd #[] none) ∧
    d.contexts = if hd.flags.ctxRetained then some (SymbolSegment.retained hd gb gr) else none

/-- A segment result supplies the exact shape and the two AT bounds. -/
theorem SymbolOutput.stored {data : Reader} {d : SymbolDictionary} (h : SymbolOutput L data d) :
    StoredDict L d := by
  obtain ⟨hd,r,gb,gr,parsed,size,g,q,ctx⟩ := h.shape
  obtain ⟨_,_,ats,_,rats,_⟩ := parseSymbolDictHeader_spec parsed
  refine ⟨h.total,h.count,h.fits,h.bytes,hd,gb,gr,size,?_,?_,g,q,ctx⟩
  · rw [ats]
    unfold SymbolDictFlags.atCount
    repeat' first | split | decide
  · rw [rats]
    unfold SymbolDictFlags.refAtCount
    split <;> decide

/-- Every entry has the shape and storage limits required by its consumers. -/
def StoredOK (L : Limits) : Stored → Prop
  | .region ri b => b.width = ri.width ∧ b.height = ri.height ∧ Fits L b
  | .dict d => StoredDict L d
  | .patterns d => PatternBound L d
  | .table t ft => t.length ≤ L.maxHuffmanLines ∧
      HuffFields t Spec.Huffman.maxPrefLen 255 ∧ FastBound ft L.maxHuffmanLines 255 255

/-- Concrete instance of the map accounting invariant. -/
abbrev StoredInv (L : Limits) (n : Nat) (st : State) := StoreInv L (StoredOK L) n st

/-- The actual code-table parser bounds both retained representations. -/
theorem stored_table {r r' : Reader} {t : Spec.Huffman.Table} {ft : Huffman.FastTable}
    (ok : Huffman.parseCodeTable L r = .ok (t,ft,r')) : StoredOK L (.table t ft) :=
  (meteredCodeTable_eq L r).2.2.2 t ft r' ok

/-- Byte-count traversals for this invariant satisfy the generic store contract. -/
theorem stored_costs (L : Limits) : StoreCosts L (StoredOK L) := by
  intro s h
  cases s with
  | region | table => exact Nat.le_add_right ..
  | dict d => exact Nat.add_le_add_left (Nat.le_trans (StoredDict.total h) (Nat.le_max_left ..)) _
  | patterns d =>
    exact Nat.add_le_add_left (Nat.le_trans (PatternBound.count h) (Nat.le_max_right ..)) _

/-- The only limit changed by forSegment is the work cap. -/
theorem stored_forSegment (L : Limits) (len : Nat) (s : Stored) :
    StoredOK (L.forSegment len) s ↔ StoredOK L s := by
  cases s with
  | region | table => rfl
  | dict d =>
    constructor <;> intro h <;> change StoredDict _ _ at h ⊢ <;>
      exact ⟨h.total,h.count,h.fits,h.bytes,h.shape⟩
  | patterns d =>
    constructor <;> intro h <;> change PatternBound _ _ at h ⊢ <;>
      exact ⟨h.wf,h.size,h.count,h.dims,h.shape,h.bytes,h.retained⟩

/-- Enter or leave a segment without changing the stored resource facts. -/
theorem storedInv_forSegment (L : Limits) (len n : Nat) (st : State) :
    StoredInv (L.forSegment len) n st ↔ StoredInv L n st := by
  constructor
  · intro h
    exact ⟨h.sum,h.retained,h.size,fun j q x e => (stored_forSegment L len x).mp (h.valid j q x e)⟩
  · intro h
    exact ⟨h.sum,h.retained,h.size,fun j q x e => (stored_forSegment L len x).mpr (h.valid j q x e)⟩

/-- A successful map query inherits the resource invariant. -/
theorem StoreInv.stored (h : StoredInv L n st) {j : Nat} (got : st.stored? j = some s) :
    StoredOK L s := by
  obtain ⟨⟨q,x⟩,get,rfl⟩ := Option.map_eq_some_iff.mp got
  exact h.valid j q x get

private def lookupOne (st : State) (node : Node) (p : Nat × Nat) : Except Error Referred :=
  match st.stored? p.1 with
  | some (.dict d) => .ok (.dict d)
  | some (.table _ ft) => .ok (.table ft)
  | _ => .error (.malformed .segment node.seg.headerStart node.number p.2)

private def referredOK (L : Limits) : Referred → Prop
  | .dict d => StoredDict L d
  | .table ft => TextTable L ft

private theorem lookupOne_ok (h : StoredInv L n st) (node : Node) (p : Nat × Nat)
    {x : Referred} (ok : lookupOne st node p = .ok x) : referredOK L x := by
  unfold lookupOne at ok
  split at ok
  · rename_i d get
    cases ok
    exact h.stored get
  · rename_i t ft get
    cases ok
    have tab := h.stored get
    simp only [StoredOK] at tab
    exact tab.2.2.weaken (Nat.le_max_right ..) (Nat.le_refl _) (Nat.le_refl _)
  · cases ok

/-- Map operations attempted and list cells charged up to the first error.
The two list traversals needed for a successful map are reserved per hit. -/
structure InputLookup where
  out : Except Error (List Referred)
  attempts : Nat
  cells : Nat

private def lookupMany (st : State) (node : Node) : List (Nat × Nat) → InputLookup
  | [] => ⟨.ok [],0,0⟩
  | p :: ps =>
    match lookupOne st node p with
    | .error e => ⟨.error e,1,0⟩
    | .ok x =>
      let tail := lookupMany st node ps
      ⟨tail.out.map (x :: ·),tail.attempts+1,tail.cells+2⟩

private theorem lookupMany_eq (st : State) (node : Node) (xs : List (Nat × Nat)) :
    let m := lookupMany st node xs
    m.out = xs.mapM (lookupOne st node) ∧ m.attempts ≤ xs.length ∧
      m.cells ≤ 2 * m.attempts := by
  induction xs with
  | nil => exact ⟨rfl,Nat.le_refl _,Nat.le_refl _⟩
  | cons p ps ih =>
    obtain ⟨eq,w,c⟩ := ih
    simp only [lookupMany,List.mapM_cons,List.length_cons,bind,Except.bind,pure,Except.pure]
    cases lookupOne st node p with
    | error => exact ⟨rfl,Nat.succ_le_succ (Nat.zero_le _),Nat.zero_le _⟩
    | ok x =>
      refine ⟨?_,Nat.succ_le_succ w,Nat.add_le_add_right c 2⟩
      dsimp only
      rw [eq]
      rfl

private theorem lookupMany_ok (h : StoredInv L n st) (node : Node) (xs : List (Nat × Nat))
    (rs : List Referred) (ok : xs.mapM (lookupOne st node) = .ok rs) :
    rs.length = xs.length ∧ ∀ x ∈ rs, referredOK L x := by
  induction xs generalizing rs with
  | nil =>
    simp only [List.mapM_nil,pure,Except.pure] at ok
    cases ok
    simp
  | cons p ps ih =>
    simp only [List.mapM_cons,bind,Except.bind,pure,Except.pure] at ok
    split at ok
    · cases ok
    rename_i x hit
    split at ok
    · cases ok
    rename_i ys tail
    cases ok
    obtain ⟨len,all⟩ := ih ys tail
    refine ⟨congrArg Nat.succ len,?_⟩
    intro y mem
    rcases List.mem_cons.mp mem with rfl | rest
    · exact lookupOne_ok h node p hit
    · exact all _ rest

/-- Include the complete zip, even when the first map lookup fails. -/
def meterInputs (st : State) (node : Node) : InputLookup :=
  let xs := node.refs.zip node.seg.header.referred
  let m := lookupMany st node xs
  {m with cells := xs.length + m.cells}

/-- Count list visits and logical map queries, including final dispatch. -/
def InputLookup.work (m : InputLookup) : Nat := 1 + m.attempts + m.cells

/-- Exact diagnostics and bounds independent of the contents of the store.
The two reference lists need not have equal lengths. -/
theorem meterInputs_eq (st : State) (node : Node) :
    let m := meterInputs st node
    m.out = referredInputs st node ∧ m.attempts ≤ node.refs.length ∧
      m.cells ≤ 3 * node.refs.length ∧ m.work ≤ 1 + 4 * node.refs.length := by
  obtain ⟨eq,w,c⟩ := lookupMany_eq st node (node.refs.zip node.seg.header.referred)
  refine ⟨eq,?_,?_,?_⟩ <;>
    simp only [InputLookup.work,meterInputs,List.length_zip] at * <;> omega

/-- Every reference returned to a symbol or text decoder is admissible,
including repeated references in their original order. -/
theorem StoreInv.inputs (h : StoredInv L n st) {node : Node} {rs : List Referred}
    (cap : node.refs.length ≤ L.maxReferredSegments) (ok : referredInputs st node = .ok rs) :
    ReferredInputs L rs := by
  obtain ⟨len,all⟩ := lookupMany_ok h node (node.refs.zip node.seg.header.referred) rs ok
  refine ⟨?_,?_,fun t mem => all (.table t) mem⟩
  · rw [len,List.length_zip]
    exact Nat.le_trans (Nat.min_le_left ..) cap
  · intro d mem
    have hd : StoredDict L d := all (.dict d) mem
    exact ⟨hd.total,hd.fits⟩

/-- Reference facts are unaffected by the receiving segment's work cap. -/
theorem ReferredInputs.forSegment {rs : List Referred} (h : ReferredInputs L rs) (len : Nat) :
    ReferredInputs (L.forSegment len) rs := ⟨h.count,h.dict,h.table⟩

/-- One list test, then at most one logical map lookup and one diagnostic
header access. Both single-reference consumers ignore trailing indices. -/
def meterReference {α : Type} (st : State) (node : Node)
    (empty : Except Error α) (select : Stored → Option α) : Nat × Except Error α :=
  match node.refs with
  | [] => (1,empty)
  | j :: _ =>
    match (st.stored? j).bind select with
    | some a => (2,.ok a)
    | none => (3,.error (.malformed .segment node.seg.headerStart node.number
        (node.seg.header.referred.headD 0)))

/-- Meter the required halftone dictionary reference. -/
def meterPatternLookup (st : State) (node : Node) : Nat × Except Error PatternDictionary :=
  meterReference st node (.error (.malformed .segment node.seg.headerStart node.number 0))
    (fun | .patterns d => some d | _ => none)

/-- Meter selection between the current page and a stored region. -/
def meterRefineLookup (st : State) (node : Node) (page : Bitmap) (fill : Bool) :
    Nat × Except Error RefineReference :=
  meterReference st node (.ok (.page page fill))
    (fun | .region ri b => some (.region ri b) | _ => none)

/-- All pattern lookup paths, including no reference, missing or wrong kind. -/
theorem meterPatternLookup_eq (st : State) (node : Node) :
    (meterPatternLookup st node).2 = referredPatterns st node ∧
    (meterPatternLookup st node).1 ≤ 3 := by
  simp only [meterPatternLookup,meterReference,referredPatterns]
  cases node.refs with
  | nil => exact ⟨rfl,show 1 ≤ 3 by decide⟩
  | cons j js =>
    dsimp only
    cases st.stored? j with
    | none => exact ⟨rfl,Nat.le_refl _⟩
    | some s => cases s <;> exact ⟨rfl,by first | exact Nat.le_refl _ | exact Nat.le_succ _⟩

/-- All refinement lookup paths, preserving the exact missing-reference number. -/
theorem meterRefineLookup_eq (st : State) (node : Node) (page : Bitmap) (fill : Bool) :
    (meterRefineLookup st node page fill).2 = refineReference st node page fill ∧
    (meterRefineLookup st node page fill).1 ≤ 3 := by
  simp only [meterRefineLookup,meterReference,refineReference]
  cases node.refs with
  | nil => exact ⟨rfl,show 1 ≤ 3 by decide⟩
  | cons j js =>
    dsimp only
    cases st.stored? j with
    | none => exact ⟨rfl,Nat.le_refl _⟩
    | some s => cases s <;> exact ⟨rfl,by first | exact Nat.le_refl _ | exact Nat.le_succ _⟩

/-- The halftone consumer obtains the same full invariant as the producer. -/
theorem StoreInv.patterns (h : StoredInv L n st) {node : Node} {d : PatternDictionary}
    (ok : referredPatterns st node = .ok d) : PatternBound L d := by
  unfold referredPatterns at ok
  split at ok
  · split at ok
    · rename_i x hit
      cases ok
      exact h.stored hit
    · cases ok
  · cases ok

/-- Page and intermediate references have bounded packed dimensions. -/
def RefineReady (L : Limits) : RefineReference → Prop
  | .page page _ => Fits L page
  | .region ri b => StoredOK L (.region ri b)

/-- The caller provides a page bound only for a refinement using that page. -/
theorem StoreInv.refinement (h : StoredInv L n st) {node : Node} {page : Bitmap}
    {fill : Bool} {ref : RefineReference} (fits : node.refs = [] → Fits L page)
    (ok : refineReference st node page fill = .ok ref) : RefineReady L ref := by
  unfold refineReference at ok
  split at ok
  · rename_i empty
    cases ok
    exact fits empty
  · split at ok
    · rename_i ri b hit
      cases ok
      exact h.stored hit
    · cases ok

/-- Release the consumed region as in the refinement arm of Control.step. -/
def meterConsume (st : State) (node : Node) : Nat × State :=
  match node.refs with
  | [] => (1,st)
  | j :: _ => (1 + releaseWork st j,st.release j)

/-- Consumption is a bounded store drop, preserving all remaining entries
and leaving page buffers and decoded state unchanged. -/
theorem StoreInv.consume (h : StoredInv L n st) (node : Node) :
    let m := meterConsume st node
    m.2 = (match node.refs with | [] => st | j :: _ => st.release j) ∧
    m.1 ≤ 1 + (2 + storedBudget L) ∧ StoreDrop st m.2 ∧ StoredInv L n m.2 := by
  unfold meterConsume
  cases node.refs with
  | nil => exact ⟨rfl,Nat.le_add_right ..,.refl _,h⟩
  | cons j js =>
    have d := store_release st j
    exact ⟨rfl,Nat.add_le_add_left (h.releaseWork (stored_costs L) j) _,d,h.drop d⟩

end JBIG2.Resources
