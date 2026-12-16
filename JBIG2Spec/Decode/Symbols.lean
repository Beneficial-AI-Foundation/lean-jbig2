import JBIG2Spec.Decode.Tables
import JBIG2Spec.Diagnostic.DictArith
import JBIG2Spec.Diagnostic.DictHuff

/-!
# Symbol dictionary segment agreement (Plan.md §§4–5 C9, C11, T.88 7.4.2)

Resolve input symbols and coding contexts in reference order. Huffman coding
without refinement forbids both context flags. Otherwise the last referred
dictionary supplies any reused contexts. The diagnostic procedures return
exported symbols and the context lists available for retention.
-/

namespace JBIG2.Spec

/-- Checked symbol dictionary segment on list bitmaps and assigned Huffman codes. -/
def decodeSymbolSegment (L : Limits) (data : Reader) (rs : List Referred) :
    Except Error SymbolDictionary := do
  let (hd, r) ← parseSymbolDictHeader data
  let fl := hd.flags
  if fl.huff && !fl.refAgg && (fl.ctxUsed || fl.ctxRetained) then
    throw (Error.malformed .symbolDict data.pos (if fl.ctxUsed then 0 else 1) 23)
  L.check .symbolsTotal (Referred.numSymbols rs) .symbolDict r.pos
  let inputs := Referred.symbols rs
  let init ← SymbolSegment.startContexts hd (Referred.dicts rs) data.pos
  if fl.huff then
    let tables ← SymbolSegment.selectTables fl (Referred.tables rs) data.pos
    let (res, gr) ← Diagnostic.DictHuff.decodeHuffman L hd inputs tables r init
    return {
      symbols := res.exported
      contexts := if fl.ctxRetained then some (SymbolSegment.retained hd [] gr) else none }
  else
    let (res, gb, gr) ← Diagnostic.DictArith.decodeArith L hd inputs r init
    return {
      symbols := res.exported
      contexts := if fl.ctxRetained then some (SymbolSegment.retained hd gb gr) else none }

/-- Segment agreement includes every exported symbol, both retained context
lists and all error fields. The control procedure establishes the sole premise
when storing user tables. -/
theorem decodeSymbolSegment_eq (L : Limits) (data : Reader) (rs : List JBIG2.Referred)
    (ht : ∀ t ∈ JBIG2.Referred.tables rs, HuffmanEquiv.WellCoded t.codes) :
    (JBIG2.decodeSymbolSegment L data rs).map JBIG2.SymbolDictionary.toSpec =
      decodeSymbolSegment L data (rs.map JBIG2.Referred.toSpec) := by
  unfold JBIG2.decodeSymbolSegment decodeSymbolSegment
  simp only [JBIG2.Referred.toSpec_numSymbols, JBIG2.Referred.toSpec_symbols,
    JBIG2.Referred.toSpec_tables, JBIG2.Referred.toSpec_dicts, bind, Except.bind]
  rcases parseSymbolDictHeader data with e | ⟨hd, r⟩
  · rfl
  simp only
  split
  · rfl
  cases L.check .symbolsTotal (JBIG2.Referred.numSymbols rs) .symbolDict r.pos with
  | error => rfl
  | ok =>
    simp only
    rw [← SymbolSegment.startContexts_eq]
    cases JBIG2.SymbolSegment.startContexts hd (JBIG2.Referred.dicts rs) data.pos with
    | error => rfl
    | ok init =>
      simp only [Except.map]
      cases hd.flags.huff with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [← Diagnostic.DictArith.decodeArith_eq]
        rcases JBIG2.SymbolSegment.decodeArith L hd (JBIG2.Referred.symbols rs) r init with
          e | ⟨res, gb, gr⟩
        · rfl
        · simp only [Except.map, pure, Except.pure, JBIG2.SymbolDictionary.toSpec]
          cases hd.flags.ctxRetained <;> rfl
      | true =>
        simp only [↓reduceIte]
        rw [← SymbolSegment.selectTables_eq]
        cases hsel : JBIG2.SymbolSegment.selectTables hd.flags (JBIG2.Referred.tables rs) data.pos with
        | error => rfl
        | ok tb =>
          obtain ⟨hi, hb⟩ := SymbolSegment.selectTables_ok hsel ht
          simp only [Except.map]
          rw [← Diagnostic.DictHuff.decodeHuffman_eq L hd (JBIG2.Referred.symbols rs) hi hb r init]
          rcases JBIG2.SymbolSegment.decodeHuffman L hd (JBIG2.Referred.symbols rs) tb r init with
            e | ⟨res, gr⟩
          · rfl
          · simp only [Except.map, pure, Except.pure, JBIG2.SymbolDictionary.toSpec]
            cases hd.flags.ctxRetained <;> rfl

end JBIG2.Spec
