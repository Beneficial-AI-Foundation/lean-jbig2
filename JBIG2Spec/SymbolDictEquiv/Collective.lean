import JBIG2Spec.SymbolDictEquiv.Columns
import JBIG2Spec.TextEquiv.HuffRefine
import JBIG2Spec.MmrEquiv

/-!
# Huffman collective bitmaps (Plan.md §4 C9, §5.1, T.88 6.5.9 and Table 19)

BMSIZE selects padded raw rows or an MMR substream. The outer Huffman reader
advances over the whole byte range even if MMR did not use it all. The source
relation records the exact suffix, original bounds and unchanged GR contexts.
-/

namespace JBIG2.Spec.SymbolDictEquiv.Collective

open JBIG2.Bitmap (strideOf)
open TextEquiv (ERel HuffRel align_remBits)

private theorem rows_eq (w s h : Nat) (bits : List Bool) :
    SymbolDict.uncompressedRows w s h bits =
      (List.range h).map fun y => (bits.drop (y * s)).take w := by
  induction h generalizing bits with
  | zero => simp [SymbolDict.uncompressedRows]
  | succ h ih =>
    rw [SymbolDict.uncompressedRows, ih, List.range_succ_eq_map]
    simp [Function.comp_def, List.drop_drop, Nat.succ_mul, Nat.add_comm]

private theorem raw_toSpec (br : BitReader) (ha : br.bpos % 8 = 0) (w h : Nat)
    (bm : JBIG2.Bitmap) (hw : bm.width = w) (hh : bm.height = h)
    (hd : bm.data = br.data.extract (br.bpos / 8) (br.bpos / 8 + strideOf w * h))
    (fit : 8 * strideOf w * h ≤ br.remBits.length) :
    bm.toSpec = ⟨w, h, SymbolDict.uncompressedRows w (8 * strideOf w) h br.remBits⟩ := by
  subst w h
  unfold JBIG2.Bitmap.toSpec Bitmap.ofFn
  rw [rows_eq]
  congr 1
  apply List.map_congr_left
  intro y hy
  have hy' := List.mem_range.mp hy
  have hw : bm.width ≤ 8 * strideOf bm.width := by unfold strideOf; omega
  have hrow := Nat.mul_le_mul_right (8 * strideOf bm.width) hy'
  rw [Nat.succ_mul, Nat.mul_comm bm.height] at hrow
  apply List.ext_getElem
  · simp; omega
  · intro x hx hx'
    have hx'': x < bm.width := by simpa using hx
    simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop,
      JBIG2.Bitmap.get, hx'', hy', and_self, ↓reduceDIte, BitReader.remBits, getElem_bitsOf]
    have e : y * (8 * strideOf bm.width) = 8 * (y * bm.stride) := by
      rw [Nat.mul_left_comm]; rfl
    simp only [e]
    have idx : (br.bpos + (8 * (y * bm.stride) + x)) / 8 =
        br.bpos / 8 + (y * bm.stride + x / 8) := by omega
    have bit : (br.bpos + (8 * (y * bm.stride) + x)) % 8 = x % 8 := by omega
    simp only [hd, ByteArray.getElem_extract, idx, bit]
    rfl

/-- A successful payload read returns the requested width and advances
the original reader to the suffix left by the specification. -/
def Payload (w : Nat) (br : BitReader) (x : JBIG2.Bitmap × BitReader)
    (y : Bitmap × List Bool) : Prop :=
  x.1.toSpec = y.1 ∧ x.1.width = w ∧ x.2.remBits = y.2 ∧
    x.2.data = br.data ∧ x.2.stop = br.stop ∧ x.2.stage = br.stage

private theorem advance (br next : BitReader) (n : Nat) (ha : br.bpos % 8 = 0)
    (hd : next.data = br.data) (hs : next.stop = br.stop)
    (hp : next.bpos = 8 * (br.bpos / 8 + n)) :
    next.remBits = br.remBits.drop (8 * n) := by
  have he : next.bpos = br.bpos + 8 * n := by omega
  simp only [BitReader.remBits, hd, hs, he, List.drop_take, List.drop_drop, Nat.sub_sub]

/-- Raw rows consume the full stride, ignoring padding pixels. -/
theorem uncompressed_sim (w h : Nat) (br : BitReader) (ha : br.bpos % 8 = 0) :
    ERel (Payload w br) (JBIG2.SymbolDict.uncompressed w h br)
      (SymbolDict.uncompressed w h br.remBits) := by
  unfold JBIG2.SymbolDict.uncompressed SymbolDict.uncompressed
  have he : 8 * strideOf w * h ≤ br.remBits.length ↔ br.bpos / 8 + strideOf w * h ≤ br.stop := by
    rw [BitReader.length_remBits, BitReader.bitsLeft, Nat.mul_assoc]
    have := br.bpos_le
    omega
  dsimp only
  simp only [show (w + 7) / 8 = strideOf w from rfl, he]
  split
  · rename_i fit
    refine ⟨raw_toSpec br ha w h _ rfl rfl rfl (he.mpr fit), rfl, ?_, rfl, rfl, rfl⟩
    rw [Nat.mul_assoc]
    exact advance br _ (strideOf w * h) ha rfl rfl rfl
  · trivial

-- Use C7 at the prescribed size. These bounds discharge only C7's wrapper
-- check. The actual collective guard is the area check at class completion.
private theorem mmr_rows (w h : Nat) (r : Reader) :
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

/-- A bounded MMR substream consumes all `n` bytes of the outer input, even
when the final row ends earlier. -/
theorem mmrCollective_sim (w h n : Nat) (br : BitReader) (ha : br.bpos % 8 = 0) :
    ERel (Payload w br) (JBIG2.SymbolDict.mmrCollective w h n br)
      (SymbolDict.mmrCollective w h n br.remBits) := by
  have he : 8 * n ≤ br.remBits.length ↔ br.bpos / 8 + n ≤ br.stop := by
    rw [BitReader.length_remBits, BitReader.bitsLeft]
    have := br.bpos_le
    omega
  unfold JBIG2.SymbolDict.mmrCollective SymbolDict.mmrCollective
  simp only [he]
  split
  · rename_i fit
    let r : Reader := ⟨br.data, br.bpos / 8, br.bpos / 8 + n, .mmr,
      Nat.le_trans fit br.stop_le, by omega⟩
    have bits : (BitReader.ofReader r .mmr).remBits = br.remBits.take (8 * n) := by
      simp only [r, BitReader.ofReader, BitReader.remBits, List.take_take,
        Nat.min_eq_left (show 8 * n ≤ 8 * br.stop - br.bpos by omega)]
      rw [show 8 * (br.bpos / 8) = br.bpos by omega,
        show 8 * (br.bpos / 8 + n) - br.bpos = 8 * n by omega]
    have hc := mmr_rows w h r
    rw [bits] at hc
    change ERel _ (match JBIG2.Mmr.decodeRows w h 0 (JBIG2.Bitmap.alloc w h false) #[]
        (BitReader.ofReader r .mmr) with
      | .ok (b, _) => .ok (b, { br with bpos := 8 * (br.bpos / 8 + n), bpos_le := by omega })
      | .error e => .error e) _
    generalize JBIG2.Mmr.decodeRows _ _ _ _ _ _ = F at hc ⊢
    generalize Mmr.decode _ _ _ = S at hc ⊢
    rcases F with e | ⟨bm, tail⟩ <;> rcases S with e' | ⟨sm, bits'⟩
    · trivial
    · exact hc.elim
    · exact hc.elim
    · exact ⟨hc.1, hc.2, advance br _ n ha rfl rfl rfl, rfl, rfl, rfl⟩
  · trivial

variable {initial : BitReader} {a : JBIG2.Text.HuffState} {b : Text.HuffState}
  {tb : JBIG2.SymbolDict.HuffTables}

/-- BMSIZE decoding, alignment and payload together. Invalid codes, OOB,
negative sizes, truncation and MMR errors fail on both sides. The returned
`HuffRel.position` determines the exact absolute position after success. -/
theorem huffCollective_sim (ht : HuffmanEquiv.WellCoded tb.bmSize.codes) (w h : Nat)
    (hr : HuffRel initial a b) :
    ERel (fun x y => x.1.toSpec = y.1 ∧ x.1.width = w ∧ HuffRel initial x.2 y.2)
      (JBIG2.SymbolDict.huffCollective tb w h a)
      (SymbolDict.huffCollective tb.toSpec w h b) := by
  have hc := HuffmanEquiv.FastTable.decode_rel tb.bmSize ht a.br
  unfold JBIG2.SymbolDict.huffCollective SymbolDict.huffCollective
  rw [← hr.bits]
  simp only [JBIG2.SymbolDict.HuffTables.toSpec]
  cases he : Huffman.decode tb.bmSize.codes a.br.remBits with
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
      simp only [hn, ↓reduceIte, SymbolDict.align, ← hb, ← align_remBits]
      have ha := br.alignToByte_spec.1
      split
      case' isTrue =>
        have rel := uncompressed_sim w h br.alignToByte ha
        generalize JBIG2.SymbolDict.uncompressed _ _ _ = F at rel ⊢
        generalize SymbolDict.uncompressed _ _ _ = S at rel ⊢
      case' isFalse =>
        have rel := mmrCollective_sim w h size.toNat br.alignToByte ha
        generalize JBIG2.SymbolDict.mmrCollective _ _ _ _ = F at rel ⊢
        generalize SymbolDict.mmrCollective _ _ _ _ = S at rel ⊢
      all_goals
        rcases F with e | ⟨bm, next⟩ <;> rcases S with _ | ⟨sm, tail⟩ <;>
          simp only [ERel, Payload, Option.map] at rel ⊢
        obtain ⟨eq, hw, bits, data, stop, stage⟩ := rel
        exact ⟨eq, hw, bits, data.trans (hd.trans hr.data), stop.trans (hs.trans hr.stop),
          stage.trans (hg.trans hr.stage), hr.gr⟩

/-- The collective source obligation for the dictionary class loop. The aggregate
tables are arbitrary because reading a collective bitmap does not consult them. -/
theorem collective_sim (p : JBIG2.SymbolDict.Params) (agg : JBIG2.Text.HuffTables)
    (ht : HuffmanEquiv.WellCoded tb.bmSize.codes) (initial : BitReader) :
    Columns.CollectiveSim p.limits (JBIG2.SymbolDict.huffSource p tb agg)
      (SymbolDict.huffSource p.toSpec tb.toSpec) (HuffRel initial) := by
  intro w h a b _ hr
  have rel := huffCollective_sim ht w h hr
  simp only [JBIG2.SymbolDict.huffSource, SymbolDict.huffSource]
  generalize JBIG2.SymbolDict.huffCollective _ _ _ _ = F at rel ⊢
  generalize SymbolDict.huffCollective _ _ _ _ = S at rel ⊢
  cases F <;> cases S <;> simp only [ERel] at rel ⊢
  exact ⟨rel.1, Nat.le_of_eq rel.2.1.symm, rel.2.2⟩

end JBIG2.Spec.SymbolDictEquiv.Collective
