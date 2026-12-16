import JBIG2Spec.Diagnostic.TextHuff
import JBIG2Spec.SymbolDictEquiv.Collective

/-!
# Collective bitmap diagnostics (Plan.md §§4–5, T.88 6.5.9, Table 19)

The size code selects raw padded rows or a bounded MMR substream.
The MMR procedure reports positions relative to the start of its input.
Translate those offsets back to the original buffer, then resume Huffman
decoding after the full BMSIZE bytes on success.
-/

namespace JBIG2.Spec.Diagnostic.Collective

open TextHuff (State StateRel)
open JBIG2.Bitmap (strideOf)

/-- Raw collective data, where the payload contains whole padded rows. -/
def uncompressed (w h : Nat) (br : BitReader) : Except Error (Bitmap × BitReader) :=
  let pos := br.bpos / 8
  let stride := (w + 7) / 8
  let n := stride * h
  if hn : pos + n ≤ br.stop then
    let rows := SymbolDict.uncompressedRows w (8 * stride) h br.remBits
    .ok (⟨w, h, rows⟩, { br with bpos := 8 * (pos + n), bpos_le := by omega })
  else .error (Error.truncated .symbolDict pos n (br.stop - pos))

/-- MMR reads only its declared bytes. The next Huffman field starts at
the end of that slice even if the rows ended earlier. -/
def mmrCollective (w h n : Nat) (br : BitReader) : Except Error (Bitmap × BitReader) :=
  let pos := br.bpos / 8
  if hn : pos + n ≤ br.stop then
    let sub : Reader := ⟨br.data, pos, pos + n, .mmr, Nat.le_trans hn br.stop_le, by omega⟩
    match Mmr.decode w h (BitReader.ofReader sub .mmr).remBits with
    | .error e => .error { e with offset := e.offset + pos }
    | .ok (bm, _) => .ok (bm, { br with bpos := 8 * (pos + n), bpos_le := by omega })
  else .error (Error.truncated .symbolDict pos n (br.stop - pos))

/-- Read SDHUFFBMSIZE, discard alignment bits and decode the collective
bitmap without touching refinement contexts. -/
def huffCollective (tb : SymbolDict.HuffTables) (w h : Nat) (s : State) :
    Except Error (Bitmap × State) := do
  let (v, br) ← Huffman.decodeReader tb.bmSize s.br
  let some size := v | throw (Error.malformed .symbolDict (br.bpos / 8) 1 16)
  if size < 0 then throw (Error.malformed .symbolDict (br.bpos / 8) 0 16)
  let (bm, next) ← if size = 0 then uncompressed w h br.alignToByte
    else mmrCollective w h size.toNat br.alignToByte
  pure (bm, { s with br := next })

/-- Agreement on all pixels, the requested width and the entire next reader. -/
def Payload (w : Nat) (x : JBIG2.Bitmap × BitReader) (y : Bitmap × BitReader) : Prop :=
  x.1.toSpec = y.1 ∧ x.1.width = w ∧ x.2 = y.2

/-- A raw payload consumes the full row strides. A short input reports
the required and available byte counts at the aligned offset. -/
theorem uncompressed_sim (w h : Nat) (br : BitReader) (ha : br.bpos % 8 = 0) :
    Rel (Payload w) (JBIG2.SymbolDict.uncompressed w h br) (uncompressed w h br) := by
  have he := SymbolDictEquiv.Collective.uncompressed_sim w h br ha
  have fits : 8 * strideOf w * h ≤ br.remBits.length ↔
      br.bpos / 8 + strideOf w * h ≤ br.stop := by
    rw [BitReader.length_remBits, BitReader.bitsLeft, Nat.mul_assoc]
    have := br.bpos_le
    omega
  unfold JBIG2.SymbolDict.uncompressed at he ⊢
  unfold SymbolDict.uncompressed at he
  unfold uncompressed
  simp only [show (w + 7) / 8 = strideOf w from rfl, fits] at he ⊢
  by_cases hf : br.bpos / 8 + strideOf w * h ≤ br.stop
  · simp only [hf, ↓reduceIte, ↓reduceDIte] at he ⊢
    exact ⟨he.1, rfl, rfl⟩
  · simp only [hf, ↓reduceDIte]
    rfl

-- C7's public entry includes page size checks. Here the caller already
-- checked collective area, so instantiate its wrapper at the given dimensions.
private theorem rows_sim (w h : Nat) (r : Reader) :
    MmrEquiv.ERel r.pos (fun x y => x.1.toSpec = y.1 ∧ x.1.width = w)
      (JBIG2.Mmr.decodeRows w h 0 (JBIG2.Bitmap.alloc w h false) #[] (BitReader.ofReader r .mmr))
      (Mmr.decode w h (BitReader.ofReader r .mmr).remBits) := by
  let L : Limits := { maxPageSide := max w h, maxPageArea := w * h }
  have ok := (checkBitmapSize_ok_iff L w h .mmr r.pos).mpr
    ⟨Nat.le_max_left _ _, Nat.le_max_right _ _, Nat.le_refl _⟩
  have hc := MmrEquiv.c7_mmr_fast_eq L w h r ok
  unfold JBIG2.Mmr.decode at hc
  rw [ok] at hc
  simp only at hc
  generalize JBIG2.Mmr.decodeRows _ _ _ _ _ _ = F at hc ⊢
  generalize hm : Mmr.decode _ _ _ = S at hc ⊢
  rcases F with e | ⟨bm, br⟩ <;> rcases S with e' | ⟨sm, bits⟩
  · exact hc
  · exact hc
  · exact hc
  · have eq : bm.toSpec = sm := hc.1
    exact ⟨eq, by rw [← JBIG2.Bitmap.toSpec_width, eq]; exact (Mmr.decode_wf hm).2.1⟩

/-- Table 19 returns the same bitmap and reader, or the same absolute
error including malformed MMR codes and truncated payloads. -/
theorem mmrCollective_sim (w h n : Nat) (br : BitReader) :
    Rel (Payload w) (JBIG2.SymbolDict.mmrCollective w h n br) (mmrCollective w h n br) := by
  unfold JBIG2.SymbolDict.mmrCollective mmrCollective
  dsimp only
  split
  · rename_i fit
    let r : Reader := ⟨br.data, br.bpos / 8, br.bpos / 8 + n, .mmr,
      Nat.le_trans fit br.stop_le, by omega⟩
    have hc := rows_sim w h r
    change Rel _ (match JBIG2.Mmr.decodeRows w h 0 (JBIG2.Bitmap.alloc w h false) #[]
        (BitReader.ofReader r .mmr) with
      | .ok (b, _) => .ok (b, { br with bpos := 8 * (br.bpos / 8 + n), bpos_le := by omega })
      | .error e => .error e) _
    dsimp only [r] at hc ⊢
    generalize JBIG2.Mmr.decodeRows _ _ _ _ _ _ = F at hc ⊢
    generalize Mmr.decode _ _ _ = S at hc ⊢
    rcases F with e | ⟨bm, next⟩ <;> rcases S with e' | ⟨sm, bits⟩
    · exact hc
    · exact hc.elim
    · exact hc.elim
    · exact ⟨hc.1, hc.2, rfl⟩
  · rfl

/-- The complete collective source obligation with exact errors and a
width equality sufficient for every column cut in the class loop. -/
theorem huffCollective_sim {tb : JBIG2.SymbolDict.HuffTables}
    (ht : HuffmanEquiv.WellCoded tb.bmSize.codes) (w h : Nat)
    {a : JBIG2.Text.HuffState} {b : State} (hr : StateRel a b) :
    Rel (fun x y => x.1.toSpec = y.1 ∧ x.1.width = w ∧ StateRel x.2 y.2)
      (JBIG2.SymbolDict.huffCollective tb w h a) (huffCollective tb.toSpec w h b) := by
  unfold JBIG2.SymbolDict.huffCollective huffCollective
  rw [Huffman.decodeReader_eq _ ht, hr.br]
  simp only [JBIG2.SymbolDict.HuffTables.toSpec, bind, Except.bind]
  rcases Huffman.decodeReader tb.bmSize.codes b.br with e | ⟨_ | size, br⟩
  · rfl
  · rfl
  by_cases hn : size < 0
  · simp only [hn, ↓reduceIte]
    rfl
  simp only [hn, ↓reduceIte]
  split
  case' isTrue =>
    have he := uncompressed_sim w h br.alignToByte br.alignToByte_spec.1
    generalize JBIG2.SymbolDict.uncompressed _ _ _ = F at he ⊢
    generalize uncompressed _ _ _ = S at he ⊢
  case' isFalse =>
    have he := mmrCollective_sim w h size.toNat br.alignToByte
    generalize JBIG2.SymbolDict.mmrCollective _ _ _ _ = F at he ⊢
    generalize mmrCollective _ _ _ _ = S at he ⊢
  all_goals
    rcases F with e | ⟨bm, next⟩ <;> rcases S with e' | ⟨sm, tail⟩
    · exact he
    · exact he.elim
    · exact he.elim
    · exact ⟨he.1, he.2.1, he.2.2, hr.gr⟩

/-- Form of the result expected by the dictionary source's collective field. -/
theorem collective_sim {tb : JBIG2.SymbolDict.HuffTables}
    (ht : HuffmanEquiv.WellCoded tb.bmSize.codes) (w h : Nat)
    {a : JBIG2.Text.HuffState} {b : State} (hr : StateRel a b) :
    Rel (fun x y => x.1.toSpec = y.1 ∧ w ≤ x.1.width ∧ StateRel x.2 y.2)
      (JBIG2.SymbolDict.huffCollective tb w h a) (huffCollective tb.toSpec w h b) := by
  have he := huffCollective_sim ht w h hr
  generalize JBIG2.SymbolDict.huffCollective _ _ _ _ = F at he ⊢
  generalize huffCollective _ _ _ _ = S at he ⊢
  cases F <;> cases S
  · exact he
  · exact he.elim
  · exact he.elim
  · exact ⟨he.1, Nat.le_of_eq he.2.1.symm, he.2.2⟩

end JBIG2.Spec.Diagnostic.Collective
