import JBIG2Spec.SymbolDictEquiv.Arithmetic
import JBIG2Spec.SymbolDictEquiv.Huffman
import JBIG2Spec.SymbolDictEquiv.Loop
import JBIG2Spec.SymbolDictEquiv.Tables

/-!
# C9 dictionary procedures and region entries (Plan.md §§4–5, T.88 6.5, 7.4.2)

The two procedures below start with arbitrary related contexts and return
the final contexts, so retained contexts can cross dictionary boundaries.
The checked specifications enforce the optional allocation and work limits.
At the region entries fresh contexts are created only after an independent
count and code-length check. Failure means an error on the fast side and
`none` on the specification side. The Huffman hypotheses concern only the
four selected tables. Table 17 and Table 18 certificates are internal.
-/

namespace JBIG2.Spec.SymbolDictEquiv.Region

open TextEquiv (ERel HuffRel)
open HuffmanSource (TablesOK)
open HuffmanEquiv (WellCoded)

/-- Arithmetic procedure from an arbitrary specification state. -/
def decodeArith (limits : Option Limits) (sp : SymbolDict.Params) (s : SymbolDict.ArithState) :
    Option (SymbolDict.Result × SymbolDict.ArithState) :=
  if sp.huff then none else Checked.decode limits sp (Symbol.arithSource limits sp) s

/-- Huffman procedure from the unread bits and current refinement contexts. -/
def decodeHuffman (limits : Option Limits) (sp : SymbolDict.Params) (tb : SymbolDict.HuffTables)
    (bits : List Bool) (gr : MQ.Contexts) : Option (SymbolDict.Result × List Bool × MQ.Contexts) :=
  if sp.huff then
    (Checked.decode limits sp (Symbol.huffSource limits sp tb) ⟨bits, gr⟩).map fun r =>
      (r.1, r.2.bits, r.2.gr)
  else none

variable {p : JBIG2.SymbolDict.Params} {start : Nat} {d : JBIG2.MQ.Dec} {gb : ByteArray}
  {s : SymbolDict.ArithState} {tb : JBIG2.SymbolDict.HuffTables}
  {gr : ByteArray} {cxs : MQ.Contexts}

/-- Arithmetic C9 including direct, single-refinement and aggregate symbols.
The code length bound is discharged at the region entry. -/
theorem decodeArith_sim (hlen : p.codeLen ≤ 63) (hr : Arithmetic.ArithRel start p ⟨d, gb⟩ s) :
    ERel (fun x y => x.1.toSpec = y.1 ∧ Arithmetic.ArithRel start p x.2 y.2)
      (JBIG2.SymbolDict.decodeArith p d gb) (decodeArith p.limits p.toSpec s) := by
  unfold JBIG2.SymbolDict.decodeArith decodeArith
  rw [show p.toSpec.huff = p.huff from rfl]
  cases p.huff with
  | true => trivial
  | false =>
    exact Checked.decode_sim (Arithmetic.arith_sim start p hlen)
      (fun _ => Arithmetic.collective_sim start p) hr

/-- Huffman C9 including collective bitmaps and both refinement paths.
The reader stays on the original input, with the exact bit suffix and GR_stats. -/
theorem decodeHuffman_sim (p : JBIG2.SymbolDict.Params) (ht : TablesOK tb)
    (hb : WellCoded tb.bmSize.codes) (br : BitReader) (hg : MQEquiv.CxRel gr cxs) :
    ERel (fun x y => x.1.toSpec = y.1 ∧ HuffRel br ⟨x.2.1, x.2.2⟩ ⟨y.2.1, y.2.2⟩)
      (JBIG2.SymbolDict.decodeHuffman p tb br gr)
      (decodeHuffman p.limits p.toSpec tb.toSpec br.remBits cxs) := by
  unfold JBIG2.SymbolDict.decodeHuffman decodeHuffman
  rw [show p.toSpec.huff = p.huff from rfl]
  cases p.huff with
  | false => trivial
  | true =>
    have he := Checked.decode_sim
      (HuffmanSource.source_sim p ht (Tables.aggTables_ok p) br)
      (fun _ => HuffmanSource.collective_sim p hb br)
      (a := ⟨br, gr⟩) (b := ⟨br.remBits, cxs⟩) ⟨rfl, rfl, rfl, rfl, hg⟩
    generalize JBIG2.SymbolDict.decode _ _ _ = F at he ⊢
    generalize Checked.decode _ _ _ _ = S at he ⊢
    rcases F with e | ⟨res, st⟩ <;> cases S <;> exact he

/-- Without limits C9 targets the original arithmetic procedure. -/
theorem decodeArith_noLimits (hl : p.limits = none) (hlen : p.codeLen ≤ 63)
    (hr : Arithmetic.ArithRel start p ⟨d, gb⟩ s) :
    ERel (fun x y => x.1.toSpec = y.1 ∧ Arithmetic.ArithRel start p x.2 y.2)
      (JBIG2.SymbolDict.decodeArith p d gb)
      (SymbolDict.decodeArith p.toSpec s.mq s.ints s.gb s.gr) := by
  have he := decodeArith_sim hlen hr
  simp only [hl, decodeArith, Symbol.arithSource_none, Checked.decode_none] at he
  exact he

/-- Without limits C9 targets the original Huffman procedure. -/
theorem decodeHuffman_noLimits (hl : p.limits = none) (ht : TablesOK tb)
    (hb : WellCoded tb.bmSize.codes) (br : BitReader) (hg : MQEquiv.CxRel gr cxs) :
    ERel (fun x y => x.1.toSpec = y.1 ∧ HuffRel br ⟨x.2.1, x.2.2⟩ ⟨y.2.1, y.2.2⟩)
      (JBIG2.SymbolDict.decodeHuffman p tb br gr)
      (SymbolDict.decodeHuffman p.toSpec tb.toSpec br.remBits cxs) := by
  have he := decodeHuffman_sim p ht hb br hg
  simp only [hl, decodeHuffman, Symbol.huffSource_none, Checked.decode_none] at he
  exact he

/-- Count and code-length limits before allocating any contexts or tables. -/
def fits (L : Limits) (hdr : SymbolDictHeader) (n : Nat) : Bool :=
  decide (hdr.numNewSyms ≤ L.maxSymbolsPerDict ∧ hdr.numExSyms ≤ L.maxSymbolsPerDict ∧
    n + hdr.numNewSyms ≤ L.maxSymbolsTotal ∧ SymbolDict.ceilLog2 (n + hdr.numNewSyms) ≤ 63)

/-- The region and segment count checks accept exactly the same inputs. -/
theorem checkDict_iff (L : Limits) (hdr : SymbolDictHeader) (n off : Nat) :
    JBIG2.SymbolDict.checkDict L hdr n off = .ok () ↔ fits L hdr n = true := by
  unfold JBIG2.SymbolDict.checkDict fits
  simp only [bind, Except.bind, Limits.check, Limits.get, pure, Except.pure, decide_eq_true_eq]
  by_cases h₁ : hdr.numNewSyms ≤ L.maxSymbolsPerDict
  · by_cases h₂ : hdr.numExSyms ≤ L.maxSymbolsPerDict
    · by_cases h₃ : n + hdr.numNewSyms ≤ L.maxSymbolsTotal
      · by_cases h₄ : SymbolDict.ceilLog2 (n + hdr.numNewSyms) ≤ 63 <;>
          simp [h₁, h₂, h₃, h₄]
      · simp [h₁, h₂, h₃]
    · simp [h₁, h₂]
  · simp [h₁]

/-- Checked arithmetic region with fresh contexts and the segment's byte list. -/
def decodeRegion (L : Limits) (hdr : SymbolDictHeader) (inputs : List Bitmap)
    (data : List UInt8) : Option (SymbolDict.Result × SymbolDict.ArithState) :=
  if hdr.flags.huff then none else
  if fits L hdr inputs.length then
    let sp := SymbolDict.Params.ofHeader hdr inputs
    decodeArith (some L) sp
      ⟨MQ.initdec data, IntCodeEquiv.IntCxs.fresh sp.codeLen,
        MQ.freshContexts (SymbolDict.genericContextCount sp),
        MQ.freshContexts (SymbolDict.refineContextCount sp)⟩
  else none

/-- Checked Huffman region on the bits following the header. Only the reader
and result are observable at this entry. -/
def decodeRegionHuffman (L : Limits) (hdr : SymbolDictHeader) (inputs : List Bitmap)
    (tables : SymbolDict.HuffTables) (bits : List Bool) : Option (SymbolDict.Result × List Bool) :=
  if fits L hdr inputs.length then
    let sp := SymbolDict.Params.ofHeader hdr inputs
    (decodeHuffman (some L) sp tables bits
      (MQ.freshContexts (SymbolDict.refineContextCount sp))).map (fun r => (r.1, r.2.1))
  else none

/-- Arithmetic region equivalence for every header, including failed dispatch,
count, size, work or code-length checks. -/
theorem c9_decodeRegion (L : Limits) (hdr : SymbolDictHeader)
    (inputs : Array JBIG2.Bitmap) (r : Reader) :
    ERel (fun x y => x.1.toSpec = y.1 ∧ Arithmetic.ArithRel r.pos
      (JBIG2.SymbolDict.Params.ofHeader hdr inputs (some L)) x.2 y.2)
      (JBIG2.SymbolDict.decodeRegion L hdr inputs r)
      (decodeRegion L hdr (inputs.toList.map JBIG2.Bitmap.toSpec)
        (MQEquiv.segment r.data r.pos r.stop)) := by
  unfold JBIG2.SymbolDict.decodeRegion decodeRegion
  cases hdr.flags.huff with
  | true => trivial
  | false =>
    rw [List.length_map, Array.length_toList]
    cases hc : JBIG2.SymbolDict.checkDict L hdr inputs.size r.pos with
    | error e =>
      have h : ¬ fits L hdr inputs.size = true := by
        rw [← checkDict_iff _ _ _ r.pos, hc]
        simp
      rw [ite_eq_right h]
      trivial
    | ok u =>
      cases u
      rw [ite_eq_left ((checkDict_iff _ _ _ _).mp hc)]
      exact decodeArith_sim (checkDict_codeLen hc)
        (Arithmetic.fresh_rel (JBIG2.SymbolDict.Params.ofHeader hdr inputs (some L)) r)

/-- Huffman region equivalence for every header and reader, with C4 certificates
on the selected tables. Both fail or return the same dictionary and unread bits. -/
theorem c9_decodeRegionHuffman (L : Limits) (hdr : SymbolDictHeader)
    (inputs : Array JBIG2.Bitmap) (ht : TablesOK tb) (hb : WellCoded tb.bmSize.codes) (r : Reader) :
    (JBIG2.SymbolDict.decodeRegionHuffman L hdr inputs tb r).toOption.map
      (fun x => (x.1.toSpec, x.2.remBits)) =
      decodeRegionHuffman L hdr (inputs.toList.map JBIG2.Bitmap.toSpec)
        tb.toSpec (BitReader.ofReader r .symbolDict).remBits := by
  unfold JBIG2.SymbolDict.decodeRegionHuffman decodeRegionHuffman
  rw [List.length_map, Array.length_toList]
  cases hc : JBIG2.SymbolDict.checkDict L hdr inputs.size r.pos with
  | error e =>
    have h : ¬ fits L hdr inputs.size = true := by
      rw [← checkDict_iff _ _ _ r.pos, hc]
      simp
    rw [ite_eq_right h]
    rfl
  | ok u =>
    cases u
    rw [ite_eq_left ((checkDict_iff _ _ _ _).mp hc)]
    let p := JBIG2.SymbolDict.Params.ofHeader hdr inputs (some L)
    have he := decodeHuffman_sim p ht hb (BitReader.ofReader r .symbolDict)
      (MQEquiv.freshContexts_rel (JBIG2.SymbolDict.refineContextCount p))
    have hl : p.limits = some L := rfl
    have hp : p.toSpec = SymbolDict.Params.ofHeader hdr (inputs.toList.map JBIG2.Bitmap.toSpec) := rfl
    rw [hl, hp] at he
    simp only [bind, Except.bind]
    rw [← hp, JBIG2.SymbolDict.refineContextCount_toSpec p, hp]
    dsimp only [p] at he ⊢
    generalize JBIG2.SymbolDict.decodeHuffman _ _ _ _ = F at he ⊢
    generalize decodeHuffman _ _ _ _ _ = S at he ⊢
    rcases F with e | ⟨res, br, gr'⟩ <;> cases S
    · rfl
    · exact he.elim
    · exact he.elim
    · exact congrArg some (Prod.ext he.1 he.2.bits)

end JBIG2.Spec.SymbolDictEquiv.Region
