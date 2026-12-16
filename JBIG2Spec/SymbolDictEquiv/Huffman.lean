import JBIG2Spec.SymbolDictEquiv.Symbol
import JBIG2Spec.SymbolDictEquiv.Collective
import JBIG2Spec.TextEquiv.HuffRefine

/-!
# C9 Huffman dictionary source (Plan.md §§4–5, T.88 6.5.8, 6.5.10 and Annex B)

The single-instance reference ID uses raw bits. An aggregate instead uses
the uniform SBSYMCODES table. Only refinement mode needs that table, so its
agreement is required precisely at the refinement and aggregate calls.
All calls share the bit reader and GR_stats through `TextEquiv.HuffRel`.
-/

namespace JBIG2.Spec.SymbolDictEquiv.HuffmanSource

open TextEquiv (ERel HuffRel RefinedHuffTablesOK)
open HuffmanEquiv (WellCoded)

/-- The selected tables used by dictionary integer calls. The separate
collective bitmap simulation accounts for SDHUFFBMSIZE. -/
structure TablesOK (tb : JBIG2.SymbolDict.HuffTables) : Prop where
  dh : WellCoded tb.dh.codes
  dw : WellCoded tb.dw.codes
  aggInst : WellCoded tb.aggInst.codes

variable {p : JBIG2.SymbolDict.Params} {tb : JBIG2.SymbolDict.HuffTables}

/-- With SDREFAGG set, the fast uniform ID table covers exactly the same
symbols and uses the same code length as the specification. -/
theorem aggTables_toSpec (hr : p.refAgg = true) :
    (JBIG2.SymbolDict.aggTables p).toSpec = SymbolDict.aggTables p.toSpec := by
  simp only [JBIG2.SymbolDict.aggTables, SymbolDict.aggTables, hr, ↓reduceIte,
    JBIG2.SymbolDict.Params.total_toSpec, JBIG2.SymbolDict.Params.codeLen_toSpec]
  rfl

/-- The Table 18 ID is read as an unsigned number, including a one-bit
minimum when the dictionary contains at most one symbol. -/
theorem symbolId_sim (p : JBIG2.SymbolDict.Params) (tb : JBIG2.SymbolDict.HuffTables)
    {initial : BitReader} {a : JBIG2.Text.HuffState} {b : Text.HuffState}
    (h : HuffRel initial a b) :
    ERel (fun x y => x.1 = y.1 ∧ HuffRel initial x.2 y.2)
      ((JBIG2.SymbolDict.huffSource p tb (JBIG2.SymbolDict.aggTables p)).symbolId a)
      ((Symbol.huffSource p.limits p.toSpec tb.toSpec).symbolId b) := by
  have he := TextEquiv.rawInt_sim (max p.codeLen 1) h
  simp only [JBIG2.SymbolDict.huffSource, Symbol.huffSource, SymbolDict.huffSource,
    JBIG2.SymbolDict.Params.codeLen_toSpec, JBIG2.Text.rawInt, Text.rawInt] at he ⊢
  generalize a.br.readBits (max p.codeLen 1) = F at he ⊢
  generalize Text.readRaw (max p.codeLen 1) b.bits = S at he ⊢
  rcases F with e | ⟨v, br⟩ <;> rcases S with _ | ⟨w, bits⟩ <;>
    simp only [ERel, Option.map_some, Option.map_none, Option.some.injEq, Int.ofNat_inj] at he ⊢
  all_goals exact he

private theorem aggregate_sim (tp : JBIG2.Text.Params) {agg : JBIG2.Text.HuffTables}
    (ha : RefinedHuffTablesOK agg) {sp : Text.HuffTables} (he : agg.toSpec = sp)
    {initial : BitReader} {a : JBIG2.Text.HuffState} {b : Text.HuffState}
    (hab : HuffRel initial a b) :
    ERel (fun x y => x.1.toSpec = y.1 ∧ HuffRel initial x.2 y.2)
      (JBIG2.Text.decodeWith tp (JBIG2.Text.huffSource tp agg) a)
      (Text.decode tp.toSpec (Symbol.nested tp.refineLimits (Text.huffSource tp.toSpec sp)) b) := by
  subst sp
  exact TextEquiv.Refinement.decodeWith_checked (TextEquiv.huff_sim_refined tp ha initial) hab

-- Definitional reduction of the standard B.15 lookup table needs deeper recursion.
set_option maxRecDepth 4096 in
/-- The complete dictionary source, including the refinement and aggregate
branches. B.1 and B.15 are shared with the aggregate size and offset tables.
The aggregate text decoder checks refined instance sizes using the dictionary
limits. The caller checks the aggregate instance count. -/
theorem source_sim (p : JBIG2.SymbolDict.Params) (ht : TablesOK tb)
    (ha : RefinedHuffTablesOK (JBIG2.SymbolDict.aggTables p)) (initial : BitReader) :
    Symbol.SourceSim p (JBIG2.SymbolDict.huffSource p tb (JBIG2.SymbolDict.aggTables p))
      (Symbol.huffSource p.limits p.toSpec tb.toSpec) (HuffRel initial) where
  int t a b h := by
    cases t with
    | iadh => exact TextEquiv.huffInt_sim ht.dh h
    | iadw => exact TextEquiv.huffInt_sim ht.dw h
    | iaai => exact TextEquiv.huffInt_sim ht.aggInst h
    | iaex => exact TextEquiv.huffInt_sim ha.rsize h
    | iardx | iardy => exact TextEquiv.huffInt_sim ha.rdx h
    | iadt | iafs | iads | iait | iari | iardw | iardh => trivial
  direct _ _ _ _ _ := trivial
  symbolId _ _ _ h := symbolId_sim p tb h
  refine hr w h ref dx dy a b hab := by
    have he := TextEquiv.huffRefine_sim (tb := JBIG2.SymbolDict.aggTables p) ha.rsize
      (JBIG2.SymbolDict.refineParams p w h ref dx dy) hab
    rw [aggTables_toSpec hr] at he
    exact he
  aggregate hr w h n syms a b _ _ hab :=
    aggregate_sim (JBIG2.SymbolDict.aggParams p w h n syms) ha (aggTables_toSpec hr) hab

/-- The nested text guard does not alter collective decoding. -/
theorem collective_sim (p : JBIG2.SymbolDict.Params) (hb : WellCoded tb.bmSize.codes)
    (initial : BitReader) :
    Columns.CollectiveSim p.limits
      (JBIG2.SymbolDict.huffSource p tb (JBIG2.SymbolDict.aggTables p))
      (Symbol.huffSource p.limits p.toSpec tb.toSpec) (HuffRel initial) :=
  Collective.collective_sim p (JBIG2.SymbolDict.aggTables p) hb initial

end JBIG2.Spec.SymbolDictEquiv.HuffmanSource
