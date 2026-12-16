import JBIG2Spec.Diagnostic.Height
import JBIG2Spec.Diagnostic.Collective
import JBIG2Spec.Decode.Contexts

/-!
# Huffman symbol dictionaries with exact diagnostics

Plan.md §§4–5 (C9, C11), T.88 (08/2018) 6.5.8–10, Tables 17–19 and 7.4.2.
The dictionary and aggregate text procedures share the absolute bit reader
and GR_stats. Table 18 reads the ID as raw bits. Table 17 uses the uniform
symbol table. A collective class uses neither and consumes its own payload.
-/

namespace JBIG2.Spec.Diagnostic.DictHuff

open MQEquiv (CxRel freshContexts_rel)
open IntCodeEquiv (cxOf)
open SymbolDictEquiv.HuffmanSource (TablesOK aggTables_toSpec)
open SymbolDictEquiv.Tables (aggTables_ok fastB1_ok fastB15_ok)
open HuffmanEquiv (WellCoded)
open TextHuff (State StateRel)

/-- Dictionary operations on coded tables, list bitmaps and refinement
contexts. Nested text checks use the dictionary's refinement limits. -/
def source (limits : Option Limits) (p : SymbolDict.Params) (tb : SymbolDict.HuffTables) :
    Dict.Source State where
  int t st :=
    match t with
    | .iadh => TextHuff.huffInt tb.dh st
    | .iadw => TextHuff.huffInt tb.dw st
    | .iaai => TextHuff.huffInt tb.aggInst st
    | .iaex => TextHuff.huffInt Huffman.codedB1 st
    | .iardx | .iardy => TextHuff.huffInt Huffman.codedB15 st
    | _ => .error (Error.malformed .symbolDict (st.br.bpos / 8) t.index 13)
  symbolId st := do
    let (id, br) ← st.br.readBits (max p.codeLen 1)
    pure (id, { st with br })
  direct _ _ st := .error (Error.malformed .symbolDict (st.br.bpos / 8) 14 13)
  refine rp st := TextHuff.huffRefine (SymbolDict.aggTables p) rp st
  aggregate tp st := Text.decode tp limits (TextHuff.source tp (SymbolDict.aggTables p)) st
  collective := Collective.huffCollective tb
  offset st := st.br.bpos / 8

variable {p : JBIG2.SymbolDict.Params} {tb : JBIG2.SymbolDict.HuffTables}
  {gr : ByteArray} {rs : MQ.Contexts}

-- Unfolding the B.15 lookup table in the offset calls needs deeper reduction.
set_option maxRecDepth 4096 in
/-- All dictionary operations preserve the exact reader and related GR_stats,
or fail with identical errors. Only the selected tables require certificates. -/
theorem source_sim (p : JBIG2.SymbolDict.Params) (ht : TablesOK tb)
    (hm : WellCoded tb.bmSize.codes) :
    Dict.SourceSim p (JBIG2.SymbolDict.huffSource p tb (JBIG2.SymbolDict.aggTables p))
      (source p.limits p.toSpec tb.toSpec) StateRel where
  offset h := congrArg (fun br => br.bpos / 8) h.br
  int t ht' _ _ h := by
    cases t with
    | iadh => exact TextHuff.huffInt_sim ht.dh h
    | iadw => exact TextHuff.huffInt_sim ht.dw h
    | iaai => exact TextHuff.huffInt_sim ht.aggInst h
    | iaex => exact TextHuff.huffInt_sim fastB1_ok h
    | iardx | iardy => exact TextHuff.huffInt_sim fastB15_ok h
    | iadt | iafs | iads | iait | iari | iardw | iardh => exact False.elim ht'
  symbolId _ a b h := by
    simp only [JBIG2.SymbolDict.huffSource, source, JBIG2.SymbolDict.Params.codeLen_toSpec, h.br]
    rcases b.br.readBits (max p.codeLen 1) with e | ⟨id, br⟩
    · rfl
    · exact ⟨rfl, rfl, h.gr⟩
  direct _ _ _ _ _ _ h := by
    simp only [JBIG2.SymbolDict.huffSource, source, h.br, Rel]
  refine hr w h ref dx dy a b hab := by
    have he := TextHuff.huffRefine_sim (aggTables_ok p).rsize
      (JBIG2.SymbolDict.refineParams p w h ref dx dy) hab
    rw [aggTables_toSpec hr] at he
    exact he
  aggregate hr w h n syms a b _ _ hab := by
    simp only [JBIG2.SymbolDict.huffSource, source, ← aggTables_toSpec hr]
    exact TextHuff.decodeWith_sim (JBIG2.SymbolDict.aggParams p w h n syms) (aggTables_ok p) hab
  collective _ w h _ _ _ hab := Collective.collective_sim hm w h hab

/-- Decode the dictionary at a supplied reader and context state, preserving
the final reader and contexts for the caller. -/
def decode (limits : Option Limits) (sp : SymbolDict.Params) (tables : SymbolDict.HuffTables)
    (br : BitReader) (cxs : MQ.Contexts) : Except Error (SymbolDict.Result × BitReader × MQ.Contexts) :=
  if sp.huff then
    (Dict.decode limits sp (source limits sp tables) ⟨br, cxs⟩).map fun x => (x.1, x.2.br, x.2.gr)
  else .error (Error.unsupported .symbolDict (br.bpos / 8) 0 2)

/-- Dictionary C9 with arbitrary initial GR_stats and reader, including
incorrect dispatch and failures inside nested text regions. -/
theorem decode_sim (p : JBIG2.SymbolDict.Params) (ht : TablesOK tb)
    (hm : WellCoded tb.bmSize.codes) (br : BitReader) (hg : CxRel gr rs) :
    Rel (fun x y => x.1.toSpec = y.1 ∧ x.2.1 = y.2.1 ∧ CxRel x.2.2 y.2.2)
      (JBIG2.SymbolDict.decodeHuffman p tb br gr)
      (decode p.limits p.toSpec tb.toSpec br rs) := by
  unfold JBIG2.SymbolDict.decodeHuffman decode
  rw [show p.toSpec.huff = p.huff from rfl]
  split
  · have he := Dict.decode_sim (source_sim p ht hm) (a := ⟨br, gr⟩) (b := ⟨br, rs⟩) ⟨rfl, hg⟩
    rcases Dict.step he with ⟨e, x, y⟩ | ⟨⟨res, st⟩, ⟨sr, s⟩, x, y, hb, hs⟩
    · rw [x, y]; rfl
    · rw [x, y]
      exact ⟨hb, hs.br, hs.gr⟩
  · rfl

/-- Decode from the start of the coded bytes with supplied GR_stats,
returning the final context list for possible retention. -/
def run (L : Limits) (sp : SymbolDict.Params) (tb : SymbolDict.HuffTables) (r : Reader)
    (gr : MQ.Contexts) : Except Error (SymbolDict.Result × MQ.Contexts) :=
  (decode (some L) sp tb (BitReader.ofReader r .symbolDict) gr).map fun x => (x.1, x.2.2)

/-- Abstraction of the final context array recovers the complete list of
states, including those changed by aggregate text refinement. -/
theorem run_eq {L : Limits} (r : Reader) (hp : p.limits = some L)
    (ht : TablesOK tb) (hm : WellCoded tb.bmSize.codes) (hr : CxRel gr rs) :
    (JBIG2.SymbolDict.decodeHuffman p tb (BitReader.ofReader r .symbolDict) gr).map
      (fun x => (x.1.toSpec, cxOf x.2.2)) = run L p.toSpec tb.toSpec r rs := by
  have he := decode_sim p ht hm (BitReader.ofReader r .symbolDict) hr
  rw [hp] at he
  unfold run
  rcases Dict.step he with ⟨e, x, y⟩ | ⟨u, v, x, y, hb, _, hs⟩
  · rw [x, y]; rfl
  · rw [x, y]
    exact congrArg Except.ok (Prod.ext hb hs.cxOf_eq)

/-- Check dictionary counts, then initialize fresh contexts or reuse
the supplied GR_stats after checking their length. -/
def decodeHuffman (L : Limits) (hd : SymbolDictHeader) (inputs : List Bitmap)
    (tb : SymbolDict.HuffTables) (r : Reader) (init : Option SymbolContexts) :
    Except Error (SymbolDict.Result × MQ.Contexts) := do
  SymbolSegment.checkDict L hd inputs.length r.pos
  let sp := SymbolDict.Params.ofHeader hd inputs
  let n := SymbolDict.refineContextCount sp
  match init with
  | none => run L sp tb r (MQ.freshContexts n)
  | some c =>
    if c.gr.length = n then run L sp tb r c.gr
    else throw (Error.malformed .symbolDict r.pos 1 22)

private theorem project {L : Limits} (r : Reader) (hp : p.limits = some L)
    (ht : TablesOK tb) (hm : WellCoded tb.bmSize.codes) (hr : CxRel gr rs) :
    (do
      let (res, _, gr') ← JBIG2.SymbolDict.decodeHuffman p tb (BitReader.ofReader r .symbolDict) gr
      pure (res, gr') : Except Error (JBIG2.SymbolDict.Result × ByteArray)).map
      (fun x => (x.1.toSpec, cxOf x.2)) = run L p.toSpec tb.toSpec r rs := by
  rw [← run_eq r hp ht hm hr]
  cases JBIG2.SymbolDict.decodeHuffman p tb (BitReader.ofReader r .symbolDict) gr <;> rfl

/-- Exact segment agreement after table selection, including wrong context
lengths, count checks, truncated codes, MMR errors and failed refinement. -/
theorem decodeHuffman_eq (L : Limits) (hd : SymbolDictHeader) (inputs : Array JBIG2.Bitmap)
    (ht : TablesOK tb) (hm : WellCoded tb.bmSize.codes)
    (r : Reader) (init : Option JBIG2.SymbolContexts) :
    (JBIG2.SymbolSegment.decodeHuffman L hd inputs tb r init).map
      (fun x => (x.1.toSpec, cxOf x.2)) =
      decodeHuffman L hd (inputs.toList.map JBIG2.Bitmap.toSpec) tb.toSpec r
        (init.map JBIG2.SymbolContexts.toSpec) := by
  unfold JBIG2.SymbolSegment.decodeHuffman decodeHuffman
  rw [List.length_map, Array.length_toList, ← SymbolSegment.checkDict_eq]
  cases JBIG2.SymbolDict.checkDict L hd inputs.size r.pos with
  | error => rfl
  | ok u =>
    cases u
    let p := JBIG2.SymbolDict.Params.ofHeader hd inputs (some L)
    cases init with
    | none => exact project (p := p) r rfl ht hm (freshContexts_rel _)
    | some c =>
      simp only [bind, Except.bind, Option.map_some, ← JBIG2.SymbolDict.Params.toSpec_ofHeader
        hd inputs (some L), JBIG2.SymbolDict.refineContextCount_toSpec, ← c.toSpec_rel.2.1]
      split
      · exact project (p := p) r rfl ht hm c.toSpec_rel.2
      · rfl

end JBIG2.Spec.Diagnostic.DictHuff
