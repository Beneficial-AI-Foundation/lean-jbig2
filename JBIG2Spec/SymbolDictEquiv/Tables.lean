import JBIG2.SymbolDict
import JBIG2Spec.TextEquiv.HuffRefine

/-!
# C9 Huffman tables for symbol dictionaries (Plan.md §§4–5, T.88 6.5.8.2 and Annex B)

Table 17 uses standard tables for the text integers and a uniform symbol-ID
table for all input and new symbols. The fast decoder omits that table when
SDREFAGG is clear. Both the empty table and every B.3 result satisfy C4.
-/

namespace JBIG2.Spec.SymbolDictEquiv.Tables

open HuffmanEquiv (WellCoded assignCodes_wellCoded)
open JBIG2.SymbolDict (fastB1 fastB6 fastB8 fastB11 fastB15 aggTables)

private theorem empty_ok : WellCoded [] := by
  simp [WellCoded, Huffman.PrefixFree]

private theorem assigned_ok (t : Huffman.Table) :
    WellCoded ((Huffman.assignCodes t).getD []) := by
  cases h : Huffman.assignCodes t with
  | none => exact empty_ok
  | some cs => exact assignCodes_wellCoded h

/-- Uniform symbol codes satisfy C4 for any count and width, including the
empty fallback when B.3 rejects the requested lengths. -/
theorem uniformTable_wellCoded (n len : Nat) :
    WellCoded (SymbolDict.uniformTable n len) :=
  assigned_ok _

/-- B.1 for export runs and refinement bitmap sizes. -/
theorem fastB1_ok : WellCoded fastB1.codes := assigned_ok Huffman.tableB1

/-- B.6 for the first S coordinate. -/
theorem fastB6_ok : WellCoded fastB6.codes := assigned_ok Huffman.tableB6

/-- B.8 for subsequent S deltas. -/
theorem fastB8_ok : WellCoded fastB8.codes := assigned_ok Huffman.tableB8

/-- B.11 for strip deltas. -/
theorem fastB11_ok : WellCoded fastB11.codes := assigned_ok Huffman.tableB11

/-- B.15 for refinement dimensions and offsets. -/
theorem fastB15_ok : WellCoded fastB15.codes := assigned_ok Huffman.tableB15

/-- Table 17 uses at least one bit per symbol ID, even for a single symbol. -/
theorem symCodes_ok (p : JBIG2.SymbolDict.Params) : WellCoded (aggTables p).symCodes.codes := by
  change WellCoded (if p.refAgg then SymbolDict.uniformTable p.total (max p.codeLen 1) else [])
  split
  · exact uniformTable_wellCoded _ _
  · exact empty_ok

/-- All C4 hypotheses for aggregate text, including RSIZE for nested refinements. -/
theorem aggTables_ok (p : JBIG2.SymbolDict.Params) :
    TextEquiv.RefinedHuffTablesOK (aggTables p) :=
  ⟨⟨fastB6_ok, fastB8_ok, fastB11_ok, fastB15_ok, fastB15_ok, fastB15_ok, fastB15_ok,
    symCodes_ok p⟩, fastB1_ok⟩

end JBIG2.Spec.SymbolDictEquiv.Tables
