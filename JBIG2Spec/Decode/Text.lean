import JBIG2Spec.Decode.Stored
import JBIG2Spec.Decode.Tables
import JBIG2Spec.Diagnostic.TextArith
import JBIG2Spec.Diagnostic.TextHuff

/-!
# Text segment agreement (Plan.md §§4–5 C9, C11, T.88 7.4.3)

Construct SBSYMS from the referred dictionaries in order. Arithmetic segments
use the symbol count to derive the ID width. Huffman segments select the
referred code tables and parse SBSYMCODES before starting the diagnostic
region procedure. Both paths return the placement header and SBREG.
-/

namespace JBIG2.Spec

/-- Checked text segment procedure on specification references (7.4.3.2). -/
def decodeTextSegment (L : Limits) (data : Reader) (rs : List Referred) :
    Except Error (RegionInfo × Bitmap) := do
  let (hd, r) ← parseTextRegionHeader data
  let n := Referred.numSymbols rs
  L.check .symbolsTotal n .text r.pos
  let symbols := Referred.symbols rs
  match hd.huffFlags with
  | none =>
    let (bm, _) ← Diagnostic.TextArith.decodeRegion L hd symbols (SymbolDict.ceilLog2 n) r
    return (hd.region, bm)
  | some hf =>
    JBIG2.Text.checkRegion L hd n r.pos
    let tb ← TextSegment.selectTables hf (Referred.tables rs) r.pos []
    let (ids, next) ← TextSegment.readSymbolCodes n r
    let (bm, _) ← Diagnostic.TextHuff.decodeRegion L hd symbols { tb with symCodes := ids } next
    return (hd.region, bm)

/-- Agreement for every text segment, including table selection, symbol-ID
parsing, resource checks and all diagnostic fields. The walk establishes the
code premise when storing the referred tables. -/
theorem decodeTextSegment_eq (L : Limits) (data : Reader) (rs : List JBIG2.Referred)
    (ht : ∀ t ∈ JBIG2.Referred.tables rs, HuffmanEquiv.WellCoded t.codes) :
    (JBIG2.decodeTextSegment L data rs).map (fun x => (x.1, x.2.toSpec)) =
      decodeTextSegment L data (rs.map JBIG2.Referred.toSpec) := by
  unfold JBIG2.decodeTextSegment decodeTextSegment
  simp only [JBIG2.Referred.toSpec_numSymbols, JBIG2.Referred.toSpec_symbols,
    JBIG2.Referred.toSpec_tables, bind, Except.bind]
  rcases parseTextRegionHeader data with e | ⟨hd, r⟩
  · rfl
  let n := JBIG2.Referred.numSymbols rs
  let symbols := JBIG2.Referred.symbols rs
  simp only
  cases L.check .symbolsTotal n .text r.pos with
  | error => rfl
  | ok =>
    simp only
    cases hd.huffFlags with
    | none =>
      have he := Diagnostic.TextArith.region_eq L hd symbols (SymbolDict.ceilLog2 n) r
      simp only
      generalize JBIG2.Text.decodeRegion _ _ _ _ _ = F at he ⊢
      generalize Diagnostic.TextArith.decodeRegion _ _ _ _ _ = S at he ⊢
      cases F <;> cases S <;> simp [Except.map, pure, Except.pure] at he ⊢ <;> exact he
    | some hf =>
      simp only
      cases JBIG2.Text.checkRegion L hd n r.pos with
      | error => rfl
      | ok =>
        let ts := JBIG2.Referred.tables rs
        let slot := JBIG2.Huffman.FastTable.ofCoded []
        have sel := TextSegment.selectTables_eq hf ts r.pos slot
        change _ = TextSegment.selectTables hf (ts.map (·.codes)) r.pos [] at sel
        simp only
        rw [← sel, ← TextSegment.readSymbolCodes_eq]
        cases ht' : JBIG2.TextSegment.selectTables hf ts r.pos slot with
        | error => rfl
        | ok tb =>
          rcases hi : JBIG2.TextSegment.readSymbolCodes n r with e | ⟨ids, next⟩
          · rfl
          have hw := TextSegment.selectTables_ok ht' ht (TextSegment.readSymbolCodes_fast_ok hi)
          have he := Diagnostic.TextHuff.region_eq L hd symbols hw next
          change _ = Diagnostic.TextHuff.decodeRegion L hd
            (symbols.toList.map JBIG2.Bitmap.toSpec) { tb.toSpec with symCodes := ids.codes }
            next at he
          simp only [Except.map]
          rw [← he]
          cases JBIG2.Text.decodeRegionHuffman L hd symbols { tb with symCodes := ids } next <;>
            rfl

end JBIG2.Spec
