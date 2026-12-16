import JBIG2.Decode
import JBIG2Spec.Decode.Page
import JBIG2Spec.Decode.Halftone
import JBIG2Spec.IntCodeEquiv

/-!
# Values retained by the control procedure

Plan.md §§4–5 (C11), T.88 (08/2018) 7.2.4, 7.4.2–5, clause 8, Annexes B and E.
The specification retains pixel lists, coded Huffman tables and individual MQ
context states. Resource charges use the packed row lengths and one byte per
context, including both context sets of a retained dictionary.
-/

namespace JBIG2

open Spec.IntCodeEquiv (cxOf cxRel_cxOf)

/-- Packed retention charge for a pixel bitmap, including row padding. -/
def Spec.Bitmap.bytes (b : Spec.Bitmap) : Nat := ((b.width + 7) / 8) * b.height

/-- Pixel abstraction preserves the charge for the complete packed data buffer. -/
theorem Bitmap.toSpec_bytes (b : Bitmap) : b.toSpec.bytes = b.data.size :=
  b.size_eq.symm

/-- The context list of any related array is unique. This also identifies
the final context values returned by a source simulation with the retained ones. -/
theorem Spec.MQEquiv.CxRel.cxOf_eq {cx : ByteArray} {cxs : Spec.MQ.Contexts}
    (h : Spec.MQEquiv.CxRel cx cxs) : cxOf cx = cxs := by
  have hc := cxRel_cxOf cx
  apply List.ext_getElem (hc.1.symm.trans h.1)
  intro i hi hj
  have he := (hc.2 i).symm.trans (h.2 i)
  simpa only [Spec.MQ.Contexts.get, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hj, Option.getD_some] using he

namespace Spec

/-- The retained GB_stats and GR_stats with the parameters required for reuse. -/
structure SymbolContexts where
  /-- SDHUFF. -/
  huff : Bool
  /-- SDREFAGG. -/
  refAgg : Bool
  /-- SDTEMPLATE. -/
  template : Nat
  /-- SDRTEMPLATE. -/
  rTemplate : Nat
  /-- SDAT. -/
  atPixels : List ATPixel
  /-- SDRAT. -/
  rAtPixels : List ATPixel
  /-- Generic contexts, in context index order. -/
  gb : MQ.Contexts
  /-- Refinement contexts, in context index order. -/
  gr : MQ.Contexts

/-- A symbol dictionary exports SDEXSYMS and optionally its bitmap contexts. -/
structure SymbolDictionary where
  /-- Exported symbols in ID order. -/
  symbols : List Bitmap
  /-- Contexts retained for subsequent dictionaries. -/
  contexts : Option SymbolContexts

/-- Count re-exported symbols again, and both retained context lists. -/
def SymbolDictionary.bytes (d : SymbolDictionary) : Nat :=
  d.symbols.foldl (fun n b => n + b.bytes) 0 +
    match d.contexts with
    | none => 0
    | some c => c.gb.length + c.gr.length

/-- An input to a symbol dictionary or text region, in segment reference order. -/
inductive Referred where
  /-- Exported symbols with any retained contexts. -/
  | dict (d : SymbolDictionary)
  /-- Codes assigned to the lines of a user Huffman table. -/
  | table (codes : Huffman.CodedTable)

namespace Referred

/-- Referred dictionaries, in order. -/
def dicts (rs : List Referred) : List SymbolDictionary :=
  rs.filterMap fun | .dict d => some d | .table _ => none

/-- Referred Huffman tables, in selector order. -/
def tables (rs : List Referred) : List Huffman.CodedTable :=
  rs.filterMap fun | .table t => some t | .dict _ => none

/-- Count symbols before assembling the list of input symbols. -/
def numSymbols (rs : List Referred) : Nat :=
  (dicts rs).foldl (fun n d => n + d.symbols.length) 0

/-- The input symbols SDINSYMS or SBSYMS. -/
def symbols (rs : List Referred) : List Bitmap :=
  (dicts rs).flatMap (·.symbols)

end Referred

/-- A finished page, with its number, page information and default pixel. -/
structure Page where
  /-- Page association. -/
  number : Nat
  /-- Page information segment. -/
  info : PageInfo
  /-- Visible pixels of the completed page. -/
  bitmap : Bitmap
  /-- Default pixel supplied to the consumer. -/
  defaultPixel : Bool

namespace Control

/-- A retained result. The table includes both the original lines and the assigned codes. -/
inductive Stored where
  /-- An intermediate region. -/
  | region (ri : RegionInfo) (b : Bitmap)
  /-- A code table segment. -/
  | table (t : Huffman.Table) (codes : Huffman.CodedTable)
  /-- A symbol dictionary. -/
  | dict (d : SymbolDictionary)
  /-- A pattern dictionary. -/
  | patterns (d : PatternDictionary)

/-- Bytes charged against maxRetainedBytes. Tables have separate limits. -/
def Stored.bytes : Stored → Nat
  | .region _ b => b.bytes
  | .table _ _ => 0
  | .dict d => d.bytes
  | .patterns d => d.bytes

/-- A page still under construction, ordered by its page information node. -/
structure OpenPage where
  /-- Page association. -/
  number : Nat
  /-- Index of the page information segment. -/
  index : Nat
  /-- Current page buffer and striping state. -/
  state : PageState

end Control
end Spec

/-- Abstract both retained context arrays and preserve their reuse parameters. -/
def SymbolContexts.toSpec (c : SymbolContexts) : Spec.SymbolContexts :=
  ⟨c.huff, c.refAgg, c.template, c.rTemplate, c.atPixels, c.rAtPixels, cxOf c.gb, cxOf c.gr⟩

/-- Both retained context lists are related to the packed arrays by C2. -/
theorem SymbolContexts.toSpec_rel (c : SymbolContexts) :
    Spec.MQEquiv.CxRel c.gb c.toSpec.gb ∧ Spec.MQEquiv.CxRel c.gr c.toSpec.gr :=
  ⟨cxRel_cxOf _, cxRel_cxOf _⟩

/-- Abstract the exported symbols and optional retained contexts. -/
def SymbolDictionary.toSpec (d : SymbolDictionary) : Spec.SymbolDictionary :=
  ⟨d.symbols.toList.map Bitmap.toSpec, d.contexts.map SymbolContexts.toSpec⟩

/-- Retaining a dictionary charges the same bytes after abstraction. -/
theorem SymbolDictionary.toSpec_bytes (d : SymbolDictionary) : d.toSpec.bytes = d.bytes := by
  simp only [toSpec, Spec.SymbolDictionary.bytes, bytes, List.foldl_map, Bitmap.toSpec_bytes,
    Array.foldl_toList]
  cases d.contexts with
  | none => rfl
  | some c =>
    simp only [Option.map_some, c.toSpec_rel.1.1, c.toSpec_rel.2.1]

/-- Abstract a referred dictionary or retain the code words of a referred table. -/
def Referred.toSpec : Referred → Spec.Referred
  | .dict d => .dict d.toSpec
  | .table t => .table t.codes

/-- Selecting dictionaries preserves order and contexts. -/
theorem Referred.toSpec_dicts (rs : List Referred) :
    Spec.Referred.dicts (rs.map toSpec) = (dicts rs).map SymbolDictionary.toSpec := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    unfold Spec.Referred.dicts dicts at *
    cases r <;> simp [toSpec, ih]

/-- Selecting tables preserves selector order and each assigned code. -/
theorem Referred.toSpec_tables (rs : List Referred) :
    Spec.Referred.tables (rs.map toSpec) = (tables rs).map (·.codes) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    unfold Spec.Referred.tables tables at *
    cases r <;> simp [toSpec, ih]

/-- The same total is used for limits and the symbol ID code length. -/
theorem Referred.toSpec_numSymbols (rs : List Referred) :
    Spec.Referred.numSymbols (rs.map toSpec) = numSymbols rs := by
  simp [Spec.Referred.numSymbols, numSymbols, toSpec_dicts, List.foldl_map, SymbolDictionary.toSpec]

/-- Concatenation of exports gives exactly the same symbol at every ID. -/
theorem Referred.toSpec_symbols (rs : List Referred) :
    Spec.Referred.symbols (rs.map toSpec) = (symbols rs).toList.map Bitmap.toSpec := by
  have aux (ds : List SymbolDictionary) (acc : Array Bitmap) :
      (ds.foldl (fun a d => a ++ d.symbols) acc).toList.map Bitmap.toSpec =
        acc.toList.map Bitmap.toSpec ++ (ds.map SymbolDictionary.toSpec).flatMap (·.symbols) := by
    induction ds generalizing acc with
    | nil => simp
    | cons d ds ih => simp [ih, SymbolDictionary.toSpec, List.append_assoc]
  simp [Spec.Referred.symbols, symbols, toSpec_dicts, aux]

/-- Abstract a completed page, preserving all metadata. -/
def Page.toSpec (p : Page) : Spec.Page :=
  ⟨p.number, p.info, p.bitmap.toSpec, p.defaultPixel⟩

/-- Abstract the buffer and state of a page in progress. -/
def Control.OpenPage.toSpec (op : Control.OpenPage) : Spec.Control.OpenPage :=
  ⟨op.number, op.index, op.state.toSpec⟩

/-- Abstract a retained result while keeping the original region or table metadata. -/
def Control.Stored.toSpec : Control.Stored → Spec.Control.Stored
  | .region ri b => .region ri b.toSpec
  | .table t ft => .table t ft.codes
  | .dict d => .dict d.toSpec
  | .patterns d => .patterns d.toSpec

/-- The retained byte total is independent of representation. -/
theorem Control.Stored.toSpec_bytes (s : Control.Stored) : s.toSpec.bytes = s.bytes := by
  cases s with
  | region _ b => exact b.toSpec_bytes
  | table => rfl
  | dict d => exact d.toSpec_bytes
  | patterns d => exact d.toSpec_bytes

namespace Spec

/-- The count used by the limit check is the length of the assembled input. -/
theorem Referred.symbols_length (rs : List Referred) :
    (symbols rs).length = numSymbols rs := by
  have aux (ds : List SymbolDictionary) (n : Nat) :
      ds.foldl (fun a d => a + d.symbols.length) n = n + (ds.flatMap (·.symbols)).length := by
    induction ds generalizing n with
    | nil => simp
    | cons d ds ih => simp [ih, Nat.add_assoc]
  simp [symbols, numSymbols, aux]

namespace SymbolSegment

/-- Parameters that must agree to reuse a dictionary's context states (7.4.2.2). -/
def sameParams (c : SymbolContexts) (hd : SymbolDictHeader) : Bool :=
  c.huff == hd.flags.huff && c.refAgg == hd.flags.refAgg && c.template == hd.flags.template &&
    c.rTemplate == hd.flags.rTemplate && c.atPixels == hd.atPixels && c.rAtPixels == hd.refAtPixels

/-- Resolve context reuse from the last referred dictionary (7.4.2.2 steps 3–4). -/
def startContexts (hd : SymbolDictHeader) (dicts : List SymbolDictionary) (offset : Nat) :
    Except Error (Option SymbolContexts) :=
  if !hd.flags.ctxUsed then .ok none
  else
    match dicts.getLast? with
    | none => .error (Error.malformed .symbolDict offset 0 21)
    | some d =>
      match d.contexts with
      | none => .error (Error.malformed .symbolDict offset 1 21)
      | some c =>
        if sameParams c hd then .ok (some c)
        else .error (Error.malformed .symbolDict offset 0 22)

/-- Attach the retaining header's parameters to the final contexts (7.4.2.2 step 7). -/
def retained (hd : SymbolDictHeader) (gb gr : MQ.Contexts) : SymbolContexts :=
  ⟨hd.flags.huff, hd.flags.refAgg, hd.flags.template, hd.flags.rTemplate, hd.atPixels,
    hd.refAtPixels, gb, gr⟩

/-- Context reuse selects the same contexts or the same complete error. -/
theorem startContexts_eq (hd : SymbolDictHeader) (ds : List JBIG2.SymbolDictionary) (off : Nat) :
    (JBIG2.SymbolSegment.startContexts hd ds off).map (Option.map JBIG2.SymbolContexts.toSpec) =
      startContexts hd (ds.map JBIG2.SymbolDictionary.toSpec) off := by
  unfold JBIG2.SymbolSegment.startContexts startContexts
  rw [List.getLast?_map]
  split
  · rfl
  · cases ds.getLast? with
    | none => rfl
    | some d =>
      obtain ⟨syms, _ | c⟩ := d
      · rfl
      · simp only [Option.map_some, JBIG2.SymbolDictionary.toSpec]
        rw [show sameParams c.toSpec hd = JBIG2.SymbolSegment.sameParams c hd from rfl]
        split <;> rfl

/-- Retention records exactly the context values related by the source simulation. -/
theorem retained_eq (hd : SymbolDictHeader) {gb gr : ByteArray} {bs rs : MQ.Contexts}
    (hb : MQEquiv.CxRel gb bs) (hr : MQEquiv.CxRel gr rs) :
    (JBIG2.SymbolSegment.retained hd gb gr).toSpec = retained hd bs rs := by
  rw [← hb.cxOf_eq, ← hr.cxOf_eq]
  rfl

end SymbolSegment

/-- Resolve symbol and table inputs using a lookup supplied by the control state.
A missing or wrong-kind result reports the first offending segment number. -/
def Control.collectInputs (lookup : Nat → Option Control.Stored) (n : Node) :
    Except Error (List Referred) :=
  (n.refs.zip n.seg.header.referred).mapM fun (j, num) =>
    match lookup j with
    | some (.dict d) => .ok (.dict d)
    | some (.table _ codes) => .ok (.table codes)
    | _ => .error (Error.malformed .segment n.seg.headerStart n.number num)

/-- Lookup agreement suffices to simulate all referred inputs, including errors. -/
theorem Control.collectInputs_eq (st : JBIG2.Control.State) (lookup : Nat → Option Control.Stored)
    (h : ∀ j, lookup j = (st.stored? j).map JBIG2.Control.Stored.toSpec) (n : Node) :
    (JBIG2.Control.referredInputs st n).map (List.map JBIG2.Referred.toSpec) =
      collectInputs lookup n := by
  unfold JBIG2.Control.referredInputs collectInputs
  generalize n.refs.zip n.seg.header.referred = refs
  induction refs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨j, num⟩ := x
    rw [List.mapM_cons, List.mapM_cons]
    simp only [bind, Except.bind, h j, ← ih]
    cases st.stored? j with
    | none => rfl
    | some s =>
      cases s with
      | region | patterns => rfl
      | dict | table =>
        simp only [Option.map_some, JBIG2.Control.Stored.toSpec]
        generalize (List.mapM _ xs : Except Error (List JBIG2.Referred)) = tail
        cases tail <;> rfl

end Spec
end JBIG2
