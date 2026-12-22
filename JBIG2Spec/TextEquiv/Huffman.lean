import JBIG2Spec.TextEquiv
import JBIG2Spec.HuffmanEquiv

/-!
# C9 for Huffman text regions (Plan.md §§4–5, T.88 6.4.5–6.4.11 and Annex B)

Use C4 on each selected table, including the symbol codes, and the bit reader
specification on CURT and RI. The source simulation covers every integer kind
and symbol ID. The separate refinement bitmap call (including SBHUFFRSIZE)
is left for the refinement proof. With SBREFINE = 0 this gives the full
decoder relation, including failure and the final reader and contexts.
-/

namespace JBIG2.Spec.TextEquiv

open HuffmanEquiv

/-- C4 obligations for all tables read by the integer and ID operations. -/
structure HuffTablesOK (tb : JBIG2.Text.HuffTables) : Prop where
  fs : WellCoded tb.fs.codes
  ds : WellCoded tb.ds.codes
  dt : WellCoded tb.dt.codes
  rdw : WellCoded tb.rdw.codes
  rdh : WellCoded tb.rdh.codes
  rdx : WellCoded tb.rdx.codes
  rdy : WellCoded tb.rdy.codes
  symCodes : WellCoded tb.symCodes.codes

/-- Keep the input range fixed while relating the unread suffix and GR_stats.
This also determines the absolute bit position, even between byte boundaries. -/
structure HuffRel (initial : BitReader) (a : JBIG2.Text.HuffState) (b : Text.HuffState) : Prop where
  bits : a.br.remBits = b.bits
  data : a.br.data = initial.data
  stop : a.br.stop = initial.stop
  stage : a.br.stage = initial.stage
  gr : MQEquiv.CxRel a.gr b.gr

variable {initial : BitReader} {a : JBIG2.Text.HuffState} {b : Text.HuffState}

/-- The absolute position is the end of the original range minus the unread bits. -/
theorem HuffRel.position (h : HuffRel initial a b) :
    a.br.bpos + b.bits.length = 8 * initial.stop := by
  rw [← h.bits, BitReader.length_remBits, ← h.stop, BitReader.bitsLeft]
  have := a.br.bpos_le
  omega

/-- A C4 lookup keeps the reader on the same input and leaves GR_stats alone. -/
theorem huffInt_sim {t : JBIG2.Huffman.FastTable} (ht : WellCoded t.codes)
    (h : HuffRel initial a b) :
    ERel (fun x y => x.1 = y.1 ∧ HuffRel initial x.2 y.2)
      (JBIG2.Text.huffInt t a) (Text.huffInt t.codes b) := by
  have hc := FastTable.decode_rel t ht a.br
  unfold JBIG2.Text.huffInt Text.huffInt
  rw [← h.bits]
  cases he : Huffman.decode t.codes a.br.remBits with
  | none =>
    rw [he] at hc
    obtain ⟨e, he'⟩ := hc
    rw [he']
    trivial
  | some r =>
    obtain ⟨v, rest⟩ := r
    rw [he] at hc
    obtain ⟨br, he', hb, hd, hs, hg⟩ := hc
    rw [he']
    exact ⟨rfl, hb, hd.trans h.data, hs.trans h.stop, hg.trans h.stage, h.gr⟩

/-- Raw bits of any width, including a truncated read. -/
theorem rawInt_sim (n : Nat) (h : HuffRel initial a b) :
    ERel (fun x y => x.1 = y.1 ∧ HuffRel initial x.2 y.2)
      (JBIG2.Text.rawInt n a) (Text.rawInt n b) := by
  unfold JBIG2.Text.rawInt Text.rawInt Text.readRaw
  rw [← h.bits, BitReader.length_remBits]
  by_cases hn : n ≤ a.br.bitsLeft
  · obtain ⟨br, he, hb, -, hd, hs, hg⟩ := BitReader.readBits_ok hn
    rw [ite_eq_left hn, he]
    exact ⟨rfl, hb, hd.trans h.data, hs.trans h.stop, hg.trans h.stage, h.gr⟩
  · rw [ite_eq_right hn]
    cases he : a.br.readBits n with
    | error => trivial
    | ok r =>
      obtain ⟨v, br⟩ := r
      exact (hn (readBits_spec he).1).elim

/-- Symbol IDs must be nonnegative and cannot be out-of-band. -/
theorem huffId_sim (p : JBIG2.Text.Params) {tb : JBIG2.Text.HuffTables}
    (ht : WellCoded tb.symCodes.codes) (h : HuffRel initial a b) :
    ERel (fun x y => x.1 = y.1 ∧ HuffRel initial x.2 y.2)
      ((JBIG2.Text.huffSource p tb).symbolId a)
      ((Text.huffSource p.toSpec tb.toSpec).symbolId b) := by
  have hc := FastTable.decode_rel tb.symCodes ht a.br
  simp only [JBIG2.Text.huffSource, Text.huffSource, JBIG2.Text.HuffTables.toSpec, ← h.bits]
  cases he : Huffman.decode tb.symCodes.codes a.br.remBits with
  | none =>
    rw [he] at hc
    obtain ⟨e, he'⟩ := hc
    rw [he']
    trivial
  | some r =>
    obtain ⟨v, rest⟩ := r
    rw [he] at hc
    obtain ⟨br, he', hb, hd, hs, hg⟩ := hc
    rw [he']
    cases v with
    | none => trivial
    | some v =>
      by_cases hv : v < 0
      · simp only [hv, ↓reduceIte, ERel]
      · simp only [hv, ↓reduceIte]
        exact ⟨rfl, hb, hd.trans h.data, hs.trans h.stop, hg.trans h.stage, h.gr⟩

/-- The integer and ID fields for either setting of SBREFINE. -/
theorem huff_sim (p : JBIG2.Text.Params) {tb : JBIG2.Text.HuffTables} (ht : HuffTablesOK tb)
    (initial : BitReader) :
    SourceSim (JBIG2.Text.huffSource p tb) (Text.huffSource p.toSpec tb.toSpec)
      (HuffRel initial) where
  int t a b h := by
    cases t with
    | iadh | iadw | iaex | iaai => trivial
    | iadt => exact huffInt_sim ht.dt h
    | iafs => exact huffInt_sim ht.fs h
    | iads => exact huffInt_sim ht.ds h
    | iait => exact rawInt_sim p.logStrips h
    | iari => exact rawInt_sim 1 h
    | iardw => exact huffInt_sim ht.rdw h
    | iardh => exact huffInt_sim ht.rdh h
    | iardx => exact huffInt_sim ht.rdx h
    | iardy => exact huffInt_sim ht.rdy h
  symbolId _ _ h := huffId_sim p ht.symCodes h

variable {p : JBIG2.Text.Params} {tb : JBIG2.Text.HuffTables}
  {gr : ByteArray} {cxs : MQ.Contexts}

/-- Transfer the loop relation through the public Huffman decoder's result packaging.
This step also applies when SBREFINE = 1. -/
theorem decodeHuffman_of_sim
    (h : ERel (fun x y => x.1.toSpec = y.1 ∧ HuffRel initial x.2 y.2)
      (JBIG2.Text.decodeWith p (JBIG2.Text.huffSource p tb) ⟨initial, gr⟩)
      (Text.decode p.toSpec (Text.huffSource p.toSpec tb.toSpec) ⟨initial.remBits, cxs⟩)) :
    ERel (fun x y => x.1.toSpec = y.1 ∧ HuffRel initial ⟨x.2.1, x.2.2⟩ ⟨y.2.1, y.2.2⟩)
      (JBIG2.Text.decodeHuffman p tb initial gr)
      (Text.decodeHuffman p.toSpec tb.toSpec initial.remBits cxs) := by
  unfold JBIG2.Text.decodeHuffman Text.decodeHuffman
  revert h
  generalize JBIG2.Text.decodeWith _ _ _ = A
  generalize Text.decode _ _ _ = B
  rcases A with e | ⟨bmp, st⟩ <;> cases B <;> simp only [ERel, Option.map_none,
    Option.map_some, imp_self]

/-- C9 for Huffman text with SBREFINE = 0, including the output bitmap, bit
position and GR_stats on success and simultaneous failure on malformed input. -/
theorem c9_text_huffman_rel (hr : p.refine = false) (ht : HuffTablesOK tb)
    (initial : BitReader) (hg : MQEquiv.CxRel gr cxs) :
    ERel (fun x y => x.1.toSpec = y.1 ∧ HuffRel initial ⟨x.2.1, x.2.2⟩ ⟨y.2.1, y.2.2⟩)
      (JBIG2.Text.decodeHuffman p tb initial gr)
      (Text.decodeHuffman p.toSpec tb.toSpec initial.remBits cxs) :=
  decodeHuffman_of_sim (decodeWith_sim (huff_sim p ht initial) hr ⟨rfl, rfl, rfl, rfl, hg⟩)

/-- C9 as an equality of the observable bitmap and unconsumed bit list. -/
theorem c9_text_huffman_eq (hr : p.refine = false) (ht : HuffTablesOK tb)
    (initial : BitReader) (hg : MQEquiv.CxRel gr cxs) :
    (JBIG2.Text.decodeHuffman p tb initial gr).toOption.map (fun x => (x.1.toSpec, x.2.1.remBits)) =
      (Text.decodeHuffman p.toSpec tb.toSpec initial.remBits cxs).map (fun y => (y.1, y.2.1)) := by
  have h := c9_text_huffman_rel hr ht initial hg
  revert h
  generalize JBIG2.Text.decodeHuffman _ _ _ _ = A
  generalize Text.decodeHuffman _ _ _ _ = B
  cases A <;> cases B <;> simp only [ERel, Except.toOption, Option.map_some, Option.map_none,
    false_implies, Option.some.injEq, Prod.mk.injEq, implies_true]
  exact fun h => ⟨h.1, h.2.bits⟩

end JBIG2.Spec.TextEquiv
