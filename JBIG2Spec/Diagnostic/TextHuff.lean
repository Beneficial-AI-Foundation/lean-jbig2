import JBIG2Spec.Diagnostic.Text
import JBIG2Spec.Decode.SymbolCodes
import JBIG2Spec.TextEquiv.HuffRefine

/-!
# Diagnostic Huffman text (Plan.md §§4–5 C9, C11, T.88 6.4.5–11 and Annex B)

Read assigned codes by list search with the checked bit reader. For Table 12,
start the specification MQ decoder on the aligned BMSIZE slice. Only its GR
contexts survive the call. The following Huffman code starts at the end of the
slice, preserving absolute offsets even when MQ consumed fewer bytes.
-/

namespace JBIG2.Spec.Diagnostic.TextHuff

/-- The shared reader records the exact position and stage for error reports. -/
structure State where
  /-- Next bit of the Huffman stream. -/
  br : BitReader
  /-- Refinement probability contexts. -/
  gr : MQ.Contexts

/-- Equal readers and corresponding GR contexts, also for nested text calls. -/
structure StateRel (a : JBIG2.Text.HuffState) (b : State) : Prop where
  br : a.br = b.br
  gr : MQEquiv.CxRel a.gr b.gr

/-- Read one coded integer, retaining OOB for the strip loop. -/
def huffInt (cs : Huffman.CodedTable) (s : State) : Except Error (Option Int × State) := do
  let (v, br) ← Huffman.decodeReader cs s.br
  return (v, { s with br })

/-- Read CURT or RI directly. -/
def rawInt (n : Nat) (s : State) : Except Error (Option Int × State) := do
  let (v, br) ← s.br.readBits n
  return (some (v : Int), { s with br })

/-- Symbol IDs must be nonnegative and cannot be OOB. Both errors use the
position at the beginning of the ID. -/
def symbolId (cs : Huffman.CodedTable) (s : State) : Except Error (Nat × State) := do
  let (v, br) ← Huffman.decodeReader cs s.br
  let some id := v | throw (Error.malformed .text (s.br.bpos / 8) 1 8)
  if id < 0 then throw (Error.malformed .text (s.br.bpos / 8) 0 8)
  return (id.toNat, { s with br })

/-- Table 12 after RDY. Invalid BMSIZE values use the offset following the
code, while truncation and refinement failures use the aligned start. -/
def huffRefine (tb : Spec.Text.HuffTables) (rp : Refine.Params) (s : State) :
    Except Error (Bitmap × State) := do
  let (v, br) ← Huffman.decodeReader tb.rsize s.br
  let some size := v | throw (Error.malformed .text (br.bpos / 8) 13 1)
  if size < 0 then throw (Error.malformed .text (br.bpos / 8) 0 7)
  let br := br.alignToByte
  let pos := br.bpos / 8
  let n := size.toNat
  if h : pos + n ≤ br.stop then
    let input := MQEquiv.segment br.data pos (pos + n)
    let some (bm, _, gr) := Refine.decode rp (MQ.initdec input) s.gr
      | throw (Error.malformed .text pos rp.grTemplate 4)
    return (bm, ⟨{ br with bpos := 8 * (pos + n), bpos_le := by omega }, gr⟩)
  else throw (Error.truncated .text pos n (br.stop - pos))

/-- Huffman source for the diagnostic text procedure. -/
def source (p : Spec.Text.Params) (tb : Spec.Text.HuffTables) : Text.Source State where
  int t s :=
    match t with
    | .iadt => huffInt tb.dt s
    | .iafs => huffInt tb.fs s
    | .iads => huffInt tb.ds s
    | .iait => rawInt p.logStrips s
    | .iari => rawInt 1 s
    | .iardw => huffInt tb.rdw s
    | .iardh => huffInt tb.rdh s
    | .iardx => huffInt tb.rdx s
    | .iardy => huffInt tb.rdy s
    | _ => .error (Error.malformed .text (s.br.bpos / 8) t.index 6)
  symbolId := symbolId tb.symCodes
  refine := huffRefine tb
  offset s := s.br.bpos / 8

variable {a : JBIG2.Text.HuffState} {b : State} {tb : JBIG2.Text.HuffTables}

/-- C4 on one integer code preserves the full reader and error record. -/
theorem huffInt_sim {ft : JBIG2.Huffman.FastTable} (ht : HuffmanEquiv.WellCoded ft.codes)
    (h : StateRel a b) :
    Rel (fun x y => x.1 = y.1 ∧ StateRel x.2 y.2)
      (JBIG2.Text.huffInt ft a) (huffInt ft.codes b) := by
  unfold JBIG2.Text.huffInt huffInt
  rw [Huffman.decodeReader_eq _ ht, h.br]
  rcases Huffman.decodeReader ft.codes b.br with e | ⟨v, br⟩
  · exact Eq.refl e
  · exact ⟨rfl, rfl, h.gr⟩

/-- Raw integer reads agree for any bit width. -/
theorem rawInt_sim (n : Nat) (h : StateRel a b) :
    Rel (fun x y => x.1 = y.1 ∧ StateRel x.2 y.2)
      (JBIG2.Text.rawInt n a) (rawInt n b) := by
  unfold JBIG2.Text.rawInt rawInt
  rw [h.br]
  rcases b.br.readBits n with e | ⟨v, br⟩
  · exact Eq.refl e
  · exact ⟨rfl, rfl, h.gr⟩

/-- C8 on the aligned slice preserves the updated contexts. Only the size
table needs to be well coded for a single refinement. -/
theorem huffRefine_sim (ht : HuffmanEquiv.WellCoded tb.rsize.codes)
    (rp : JBIG2.Refine.Params) (h : StateRel a b) :
    Rel (fun x y => x.1.toSpec = y.1 ∧ StateRel x.2 y.2)
      (JBIG2.Text.huffRefine tb rp a) (huffRefine tb.toSpec rp.toSpec b) := by
  unfold JBIG2.Text.huffRefine huffRefine
  rw [Huffman.decodeReader_eq _ ht, h.br]
  simp only [JBIG2.Text.HuffTables.toSpec, bind, Except.bind]
  rcases Huffman.decodeReader tb.rsize.codes b.br with e | ⟨_ | size, br⟩
  · exact Eq.refl e
  · exact Eq.refl _
  by_cases hn : size < 0
  · simp only [hn, ↓reduceIte]
    exact Eq.refl _
  by_cases hf : br.alignToByte.bpos / 8 + size.toNat ≤ br.alignToByte.stop
  · simp only [hn, hf, ↓reduceIte, ↓reduceDIte]
    have hr := RefineEquiv.c8_refine_fast_rel rp
      (MQEquiv.init_sim br.alignToByte.data (br.alignToByte.bpos / 8)
        (br.alignToByte.bpos / 8 + size.toNat) a.gr b.gr h.gr)
    generalize JBIG2.Refine.decode _ _ = F at hr ⊢
    generalize Refine.decode _ _ _ = S at hr ⊢
    cases hr with
    | none => exact Eq.refl _
    | some hout => exact ⟨hout.1, rfl, hout.2.cx⟩
  · simp only [hn, hf, ↓reduceIte, ↓reduceDIte]
    exact Eq.refl _

/-- Exact agreement for every source operation, including unused integer kinds. -/
theorem source_sim (p : JBIG2.Text.Params) (ht : TextEquiv.RefinedHuffTablesOK tb) :
    Text.SourceSim p (JBIG2.Text.huffSource p tb) (source p.toSpec tb.toSpec) StateRel where
  int t a b h := by
    cases t with
    | iadh | iadw | iaex | iaai =>
      simp only [JBIG2.Text.huffSource, source, h.br]
      exact Eq.refl _
    | iadt => exact huffInt_sim ht.dt h
    | iafs => exact huffInt_sim ht.fs h
    | iads => exact huffInt_sim ht.ds h
    | iait => exact rawInt_sim p.logStrips h
    | iari => exact rawInt_sim 1 h
    | iardw => exact huffInt_sim ht.rdw h
    | iardh => exact huffInt_sim ht.rdh h
    | iardx => exact huffInt_sim ht.rdx h
    | iardy => exact huffInt_sim ht.rdy h
  symbolId a b h := by
    simp only [JBIG2.Text.huffSource, source, JBIG2.Text.HuffTables.toSpec, symbolId,
      Huffman.decodeReader_eq _ ht.symCodes, h.br, bind, Except.bind]
    rcases Huffman.decodeReader tb.symCodes.codes b.br with e | ⟨_ | v, br⟩
    · exact Eq.refl e
    · exact Eq.refl _
    by_cases hn : v < 0
    · simp only [hn, ↓reduceIte]
      exact Eq.refl _
    · simp only [hn, ↓reduceIte]
      exact ⟨rfl, rfl, h.gr⟩
  refine _ _ _ _ _ _ _ _ h := huffRefine_sim ht.rsize _ h
  offset _ _ h := congrArg (fun br => br.bpos / 8) h.br

/-- Text loop from arbitrary related states, including aggregate symbols. -/
theorem decodeWith_sim (p : JBIG2.Text.Params) (ht : TextEquiv.RefinedHuffTablesOK tb)
    (h : StateRel a b) :
    Rel (fun x y => x.1.toSpec = y.1 ∧ StateRel x.2 y.2)
      (JBIG2.Text.decodeWith p (JBIG2.Text.huffSource p tb) a)
      (Text.decode p.toSpec p.refineLimits (source p.toSpec tb.toSpec) b) :=
  Text.decodeWith_sim (source_sim p ht) h

/-- Return the updated bit reader and GR contexts to the calling procedure. -/
def decodeHuffman (p : Spec.Text.Params) (limits : Option Limits) (tables : Spec.Text.HuffTables)
    (br : BitReader) (gr : MQ.Contexts) : Except Error (Bitmap × BitReader × MQ.Contexts) := do
  let (bm, s) ← Text.decode p limits (source p tables) ⟨br, gr⟩
  return (bm, s.br, s.gr)

/-- A nested Huffman decode preserves the reader and related GR contexts. -/
theorem decodeHuffman_sim (p : JBIG2.Text.Params) (ht : TextEquiv.RefinedHuffTablesOK tb)
    (br : BitReader) {gr : ByteArray} {cxs : MQ.Contexts} (hg : MQEquiv.CxRel gr cxs) :
    Rel (fun x y => x.1.toSpec = y.1 ∧ x.2.1 = y.2.1 ∧ MQEquiv.CxRel x.2.2 y.2.2)
      (JBIG2.Text.decodeHuffman p tb br gr)
      (decodeHuffman p.toSpec p.refineLimits tb.toSpec br cxs) := by
  have he := decodeWith_sim p ht (a := ⟨br, gr⟩) (b := ⟨br, cxs⟩) ⟨rfl, hg⟩
  unfold JBIG2.Text.decodeHuffman decodeHuffman
  generalize JBIG2.Text.decodeWith _ _ _ = F at he ⊢
  generalize Text.decode _ _ _ _ = S at he ⊢
  rcases F with e | ⟨bm, st⟩ <;> rcases S with d | ⟨bmp, s⟩
  · exact he
  · exact False.elim he
  · exact False.elim he
  · exact ⟨he.1, he.2.br, he.2.gr⟩

/-- Region entry after symbol-ID table parsing. Check the region and initialize
fresh GR contexts before reading the first code. -/
def decodeRegion (L : Limits) (hdr : TextRegionHeader) (symbols : List Bitmap)
    (tables : Spec.Text.HuffTables) (r : Reader) : Except Error (Bitmap × BitReader) := do
  JBIG2.Text.checkRegion L hdr symbols.length r.pos
  let p := Spec.Text.Params.ofHeader hdr symbols 0
  let (bm, br, _) ← decodeHuffman p (some L) tables (BitReader.ofReader r .text)
    (MQ.freshContexts (Spec.Text.refineContextCount p))
  return (bm, br)

/-- C9 and C11 for a Huffman region, with exact errors and final reader. -/
theorem region_eq (L : Limits) (hdr : TextRegionHeader) (symbols : Array JBIG2.Bitmap)
    (ht : TextEquiv.RefinedHuffTablesOK tb) (r : Reader) :
    (JBIG2.Text.decodeRegionHuffman L hdr symbols tb r).map (fun x => (x.1.toSpec, x.2)) =
      decodeRegion L hdr (symbols.toList.map JBIG2.Bitmap.toSpec) tb.toSpec r := by
  unfold JBIG2.Text.decodeRegionHuffman decodeRegion
  rw [List.length_map, Array.length_toList]
  cases JBIG2.Text.checkRegion L hdr symbols.size r.pos with
  | error e => rfl
  | ok u =>
    cases u
    let p := JBIG2.Text.Params.ofHeader hdr symbols 0 (some L)
    let br := BitReader.ofReader r .text
    have he := decodeHuffman_sim p ht br
      (MQEquiv.freshContexts_rel (JBIG2.Text.refineContextCount p))
    let ps := Spec.Text.Params.ofHeader hdr (symbols.toList.map JBIG2.Bitmap.toSpec) 0
    change Rel _ _ (decodeHuffman ps (some L) tb.toSpec br
      (MQ.freshContexts (Spec.Text.refineContextCount ps))) at he
    simp only [bind, Except.bind]
    generalize JBIG2.Text.decodeHuffman _ _ _ _ = F at he ⊢
    generalize decodeHuffman _ _ _ _ _ = S at he ⊢
    rcases F with e | ⟨bm, br', gr⟩ <;> rcases S with d | ⟨bmp, br'', cxs⟩
    · exact congrArg Except.error (show e = d from he)
    · exact False.elim he
    · exact False.elim he
    · exact congrArg Except.ok (Prod.ext he.1 he.2.1)

end JBIG2.Spec.Diagnostic.TextHuff
