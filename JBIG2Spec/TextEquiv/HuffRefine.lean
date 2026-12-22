import JBIG2Spec.TextEquiv.Huffman
import JBIG2Spec.TextEquiv.Refinement
import JBIG2Spec.RefineEquiv

/-!
# C9 for Huffman text including refinement (Plan.md §§4–5, T.88 6.4.11, Table 12)

After reading BMSIZE with C4, discard padding through the next byte boundary.
The spec reconstructs the next BMSIZE bytes from bits. C8 runs on exactly this
slice with fresh MQ registers and the current refinement contexts. The next
Huffman read starts after the slice regardless of how many bytes MQ inspected.
-/

namespace JBIG2.Spec.TextEquiv

private theorem byte_roundtrip : ∀ x : UInt8, (bitsToNat 0 (byteBits x)).toUInt8 = x := by
  decide +kernel

private theorem bits_drop (xs : List UInt8) (i : Nat) (hi : i ≤ xs.length) :
    (bitsOfList xs).drop (8 * i) = bitsOfList (xs.drop i) := by
  have hl : (bitsOfList (xs.take i)).length = 8 * i := by
    rw [length_bitsOfList, List.length_take, Nat.min_eq_left hi]
  have he : bitsOfList xs = bitsOfList (xs.take i) ++ bitsOfList (xs.drop i) := by
    rw [bitsOfList, bitsOfList, bitsOfList, ← List.flatMap_append, List.take_append_drop]
  rw [he, ← hl, List.drop_left]

private theorem bytes_take (n : Nat) (xs : List UInt8) (k : Nat)
    (hn : n ≤ xs.length) (hk : 8 * n ≤ k) :
    Text.bytesOfBits n ((bitsOfList xs).take k) = xs.take n := by
  induction n generalizing xs k with
  | zero => simp [Text.bytesOfBits]
  | succ n ih =>
    cases xs with
    | nil => simp at hn
    | cons x xs =>
      have e : bitsOfList (x :: xs) = byteBits x ++ bitsOfList xs := by
        simp [bitsOfList]
      rw [Text.bytesOfBits, e, List.take_take, Nat.min_eq_left (by omega),
        List.drop_take, ← length_byteBits x, List.take_left, List.drop_left,
        byte_roundtrip, length_byteBits, ih xs (k - 8) (by simpa using hn) (by omega)]
      rfl

/-- A byte-aligned reader and the spec's reconstruction give the same MQ input. -/
theorem bytesOfBits_segment (br : BitReader) (ha : br.bpos % 8 = 0) (n : Nat)
    (hn : br.bpos / 8 + n ≤ br.stop) :
    Text.bytesOfBits n br.remBits = MQEquiv.segment br.data (br.bpos / 8) (br.bpos / 8 + n) := by
  have hs : br.stop ≤ br.data.data.toList.length := by
    rw [Array.length_toList]; exact br.stop_le
  unfold BitReader.remBits bitsOf MQEquiv.segment
  have he := bits_drop br.data.data.toList (br.bpos / 8) (by omega)
  rw [show 8 * (br.bpos / 8) = br.bpos by omega] at he
  rw [he, Nat.add_sub_cancel_left]
  exact bytes_take _ _ _ (by rw [List.length_drop]; omega) (by omega)

private theorem remBits_advance (br next : BitReader) (k : Nat)
    (hd : next.data = br.data) (hs : next.stop = br.stop) (hp : next.bpos = br.bpos + k) :
    next.remBits = br.remBits.drop k := by
  simp only [BitReader.remBits, hd, hs, hp, List.drop_take, List.drop_drop, Nat.sub_sub]

/-- The spec drops the remaining length modulo eight because the end is byte aligned. -/
theorem align_remBits (br : BitReader) :
    br.alignToByte.remBits = br.remBits.drop (br.remBits.length % 8) := by
  apply remBits_advance br br.alignToByte _ rfl rfl
  rw [BitReader.length_remBits, BitReader.bitsLeft]
  obtain ⟨h₁, h₂, h₃, _⟩ := br.alignToByte_spec
  have := br.bpos_le
  omega

variable {initial : BitReader} {a : JBIG2.Text.HuffState} {b : Text.HuffState}
  {tb : JBIG2.Text.HuffTables} {p : JBIG2.Text.Params}

/-- Table 12 from the BMSIZE code through the refinement bitmap, with arbitrary
reference and GR_stats. Bad codes, OOB, negative sizes, truncation and C8 failure
all give simultaneous failure. -/
theorem huffRefine_sim (ht : HuffmanEquiv.WellCoded tb.rsize.codes)
    (rp : JBIG2.Refine.Params) (h : HuffRel initial a b) :
    ERel (fun x y => x.1.toSpec = y.1 ∧ HuffRel initial x.2 y.2)
      (JBIG2.Text.huffRefine tb rp a) (Text.huffRefine tb.toSpec rp.toSpec b) := by
  have hc := HuffmanEquiv.FastTable.decode_rel tb.rsize ht a.br
  unfold JBIG2.Text.huffRefine Text.huffRefine
  rw [← h.bits]
  simp only [JBIG2.Text.HuffTables.toSpec]
  cases he : Huffman.decode tb.rsize.codes a.br.remBits with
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
    | some size =>
      by_cases hn : size < 0
      · simp only [hn, ↓reduceIte, ERel]
      simp only [hn, ↓reduceIte, ← hb, ← align_remBits]
      have ha := br.alignToByte_spec.1
      have hbound : 8 * size.toNat ≤ br.alignToByte.remBits.length ↔
          br.alignToByte.bpos / 8 + size.toNat ≤ br.alignToByte.stop := by
        rw [BitReader.length_remBits, BitReader.bitsLeft]
        have := br.alignToByte.bpos_le
        omega
      by_cases hf : br.alignToByte.bpos / 8 + size.toNat ≤ br.alignToByte.stop
      · simp only [hbound, hf, ↓reduceDIte, ↓reduceIte]
        rw [bytesOfBits_segment _ ha _ hf]
        have hr := RefineEquiv.c8_refine_fast_rel rp
          (MQEquiv.init_sim br.alignToByte.data (br.alignToByte.bpos / 8)
            (br.alignToByte.bpos / 8 + size.toNat) a.gr b.gr h.gr)
        generalize JBIG2.Refine.decode _ _ = F at hr ⊢
        generalize Refine.decode _ _ _ = S at hr ⊢
        cases hr with
        | none => trivial
        | some hout =>
          refine ⟨hout.1, ?_, hd.trans h.data, hs.trans h.stop, hg.trans h.stage, hout.2.cx⟩
          apply remBits_advance br.alignToByte _ (8 * size.toNat)
          · rfl
          · rfl
          · dsimp only
            omega
      · simp only [hbound, hf, ↓reduceDIte, ↓reduceIte, ERel]

/-- C4 hypotheses including the refinement size table. -/
structure RefinedHuffTablesOK (tb : JBIG2.Text.HuffTables) : Prop extends HuffTablesOK tb where
  rsize : HuffmanEquiv.WellCoded tb.rsize.codes

/-- Full source simulation including the Table 12 call. -/
theorem huff_sim_refined (p : JBIG2.Text.Params) (ht : RefinedHuffTablesOK tb)
    (initial : BitReader) :
    Refinement.SourceSim p (JBIG2.Text.huffSource p tb) (Text.huffSource p.toSpec tb.toSpec)
      (HuffRel initial) where
  toSourceSim := huff_sim p ht.toHuffTablesOK initial
  refine _ _ _ _ _ _ _ _ h := huffRefine_sim ht.rsize _ h

variable {gr : ByteArray} {cxs : MQ.Contexts}

/-- Full C9 against the original Huffman spec with refinement size checks disabled. -/
theorem c9_text_huffman_refined (hl : p.refineLimits = none) (ht : RefinedHuffTablesOK tb)
    (initial : BitReader) (hg : MQEquiv.CxRel gr cxs) :
    ERel (fun x y => x.1.toSpec = y.1 ∧ HuffRel initial ⟨x.2.1, x.2.2⟩ ⟨y.2.1, y.2.2⟩)
      (JBIG2.Text.decodeHuffman p tb initial gr)
      (Text.decodeHuffman p.toSpec tb.toSpec initial.remBits cxs) :=
  decodeHuffman_of_sim (Refinement.decodeWith_noLimits (huff_sim_refined p ht initial)
    hl ⟨rfl, rfl, rfl, rfl, hg⟩)

/-- Successful fast decoding also agrees with the unguarded spec under finite limits. -/
theorem c9_text_huffman_some (ht : RefinedHuffTablesOK tb) (hg : MQEquiv.CxRel gr cxs)
    {bm : JBIG2.Bitmap} {br : BitReader} {gr' : ByteArray}
    (hok : JBIG2.Text.decodeHuffman p tb initial gr = .ok (bm, br, gr')) :
    ∃ st : Text.HuffState, Text.decodeHuffman p.toSpec tb.toSpec initial.remBits cxs =
      some (bm.toSpec, st.bits, st.gr) ∧ HuffRel initial ⟨br, gr'⟩ st := by
  unfold JBIG2.Text.decodeHuffman at hok
  cases he : JBIG2.Text.decodeWith p (JBIG2.Text.huffSource p tb) ⟨initial, gr⟩ with
  | error e => rw [he] at hok; cases hok
  | ok r =>
    obtain ⟨bmp, st⟩ := r
    rw [he] at hok
    cases hok
    obtain ⟨st', hs, hrel⟩ := Refinement.decodeWith_ok (huff_sim_refined p ht initial)
      (b := ⟨initial.remBits, cxs⟩) ⟨rfl, rfl, rfl, rfl, hg⟩ he
    refine ⟨st', ?_, hrel⟩
    unfold Text.decodeHuffman
    rw [hs]
    rfl

/-- Huffman text specification enforcing the same optional size limits at Table 12. -/
def checkedHuffman (p : JBIG2.Text.Params) (tb : Text.HuffTables)
    (bits : List Bool) (gr : MQ.Contexts) : Option (Bitmap × Text.HuffState) :=
  Text.decode p.toSpec (Refinement.checked p (Text.huffSource p.toSpec tb)) ⟨bits, gr⟩

/-- Exact C9 with arbitrary refinement limits, including failures and GR_stats. -/
theorem c9_text_huffman_checked (p : JBIG2.Text.Params) (ht : RefinedHuffTablesOK tb)
    (initial : BitReader) (hg : MQEquiv.CxRel gr cxs) :
    ERel (fun x y => x.1.toSpec = y.1 ∧ HuffRel initial ⟨x.2.1, x.2.2⟩ y.2)
      (JBIG2.Text.decodeHuffman p tb initial gr)
      (checkedHuffman p tb.toSpec initial.remBits cxs) := by
  have he := Refinement.decodeWith_checked (huff_sim_refined p ht initial)
    (a := ⟨initial, gr⟩) (b := ⟨initial.remBits, cxs⟩) ⟨rfl, rfl, rfl, rfl, hg⟩
  unfold JBIG2.Text.decodeHuffman checkedHuffman
  generalize JBIG2.Text.decodeWith _ _ _ = F at he ⊢
  generalize Text.decode _ _ _ = S at he ⊢
  rcases F with e | ⟨bmp, st⟩ <;> cases S <;> exact he

/-- Region specification after table selection, including the initial size check. -/
def checkedHuffmanRegion (L : Limits) (hdr : TextRegionHeader) (symbols : Array JBIG2.Bitmap)
    (tb : Text.HuffTables) (r : Reader) : Option (Bitmap × List Bool) :=
  match JBIG2.Text.checkRegion L hdr symbols.size r.pos with
  | .error _ => none
  | .ok () =>
    let p := JBIG2.Text.Params.ofHeader hdr symbols 0 (some L)
    (checkedHuffman p tb (BitReader.ofReader r .text).remBits
      (MQ.freshContexts (Text.refineContextCount p.toSpec))).map (fun x => (x.1, x.2.bits))

/-- At the Huffman region entry the same bitmap and unread bits are returned,
or both decoders fail. All limits and either setting of SBREFINE are covered. -/
theorem c9_decodeRegionHuffman (L : Limits) (hdr : TextRegionHeader)
    (symbols : Array JBIG2.Bitmap) (ht : RefinedHuffTablesOK tb) (r : Reader) :
    (JBIG2.Text.decodeRegionHuffman L hdr symbols tb r).toOption.map
      (fun x => (x.1.toSpec, x.2.remBits)) = checkedHuffmanRegion L hdr symbols tb.toSpec r := by
  unfold JBIG2.Text.decodeRegionHuffman checkedHuffmanRegion
  cases JBIG2.Text.checkRegion L hdr symbols.size r.pos with
  | error e => rfl
  | ok u =>
    cases u
    let p := JBIG2.Text.Params.ofHeader hdr symbols 0 (some L)
    let br := BitReader.ofReader r .text
    have he := c9_text_huffman_checked p ht br
      (MQEquiv.freshContexts_rel (JBIG2.Text.refineContextCount p))
    change ERel _ _ (checkedHuffman p tb.toSpec br.remBits
      (MQ.freshContexts (Text.refineContextCount p.toSpec))) at he
    simp only [Bind.bind, Except.bind]
    generalize JBIG2.Text.decodeHuffman _ _ _ _ = F at he ⊢
    generalize checkedHuffman _ _ _ _ = S at he ⊢
    rcases F with e | ⟨bm, br', gr'⟩ <;> cases S
    · rfl
    · exact he.elim
    · exact he.elim
    · exact congrArg some (Prod.ext he.1 he.2.bits)

end JBIG2.Spec.TextEquiv
