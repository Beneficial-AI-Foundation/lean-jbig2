import JBIG2.Mmr
import JBIG2Spec.HuffmanEquiv
import JBIG2Encode.Mmr

/-!
# C7: the fast MMR decoder equals the specification; decoding inverts the encoder
(Plan.md §4 C7, §5.1; T.88 6.2.6; ITU-T T.6)

`JBIG2.Mmr.decode` (`JBIG2/Mmr.lean`: lookup tables over the byte-backed `BitReader`, packed
rows, changing-element arrays) against `JBIG2.Spec.Mmr.decode` (`JBIG2Spec/Mmr.lean`: bit by
bit over a `List Bool`), linked through `BitReader.remBits` (`JBIG2/Bytes.lean`), and the
reference encoder `JBIG2.Encode.Mmr` (`JBIG2Encode/Mmr.lean`) through bytes.

## Headlines

* `c7_mmr_fast_eq`: for every byte reader `r` and every size that passes the `Limits` check,
  `ERel r.pos …` relates `JBIG2.Mmr.decode L w h r` and
  `Spec.Mmr.decode w h (BitReader.ofReader r .mmr).remBits`: both fail and the fast error is
  the spec's with its offset shifted by `r.pos` (`shiftE`), or both succeed, the fast bitmap
  abstracts to the spec's (`toSpec`) and the returned reader (same buffer and end) holds
  exactly the bits the spec returns.
* `c7_mmr_spec_roundTrip`: `Spec.Mmr.decode w h (bitsOfList (encodeBytes b eofb)) = .ok (b, [])`
  for a well-formed `b`; `c7_mmr_spec_roundTrip_tail`: with trailing bytes after an `EOFB`.
* `c7_mmr_roundTrip`: the fast decoder on `encodeBytes b eofb (++ tail)` returns a bitmap
  that abstracts to `b` and a reader at the start of `tail`.

## The layers

1. **Bits.** `peekPad_eq`: the four-byte `peekPad` is `peekBitsPad` for `k ≤ 25`, proved bit
   by bit (`Nat.testBit`).
2. **Codes.** `readCode_rel`: a table hit names a code of the list that is the first `n`
   remaining bits (`entries_ok`), so with a prefix-free list it is the spec's `lookup`
   (`lookup_of_mem`); the slow path is the spec's rule on a window of `min W bitsLeft` bits,
   which sees every code since all codes fit the width (`Good`). `readRun_rel` follows.
3. **Rows.** The reference row as changing elements: `changesOf_eq` (the byte-skipping scan
   lists exactly the columns whose pixel differs from the one before), and `refB1B2_spec`
   (`b1`/`b2` from the first index above `a0`, whatever the search hint, by the parity of the
   index). `rowOf_paint`: the byte-level `paint` is the spec's `paint` on row `y`.
   `decodeRow_rel`: one row, same fuel, state abstracted by `rowOf` and
   `start ↔ a0 = none`. `decodeRows_rel`: the rows, each reference row being the previous
   decoded row.
4. **Region.** `skipEofb_rel`, the alignment (`toReader` rounds up; the spec's list starts on
   a byte boundary), and the size check, giving `c7_mmr_fast_eq`.
5. **Bytes.** `bitsOfList_packBits` (packing appends zeros up to a byte boundary), so after
   the rows only `EOFB` and the padding are left, which `skipEofb` and `align` consume.

## Unfolding the fast decoders

Lean cannot generate the equation lemmas of `JBIG2.Mmr.decodeRow`/`decodeRows`: the check
reduces `readCode modeTable`, which evaluates the 4096-entry mode table (maximum recursion,
or minutes and gigabytes with the limits raised). `decodeRowT T` (the same body with the
table as a parameter, written with `decodeRow`'s own auxiliary matchers) and `decodeRowsF R`
(the compiled `Nat.brecOn` body of `decodeRows` with the row decoder as a parameter) are
proved equal to the originals by `delta`, `generalize` of the table (resp. row decoder),
`revert` and `exact id (fun _ => rfl)` (`decodeRow_eq`, `decodeRows_eq`); the `id` keeps
`instantiateMVars` from beta-reducing the abstraction, which would make the kernel compare
the concrete instances. All reasoning is then about an abstract table.
-/

namespace JBIG2.Spec.MmrEquiv

open JBIG2 JBIG2.Spec.Mmr

/-! ## `peekPad` is the zero-padded lookahead -/

/-- Bit `j` of `peekBitsPadAux b i acc k`: the bit at `i + k − 1 − j` for `j < k`, else a
bit of the accumulator. -/
private theorem testBit_peekBitsPadAux (b : BitReader) (k : Nat) : ∀ (i acc j : Nat),
    (b.peekBitsPadAux i acc k).testBit j =
      if j < k then b.bitAtPad (i + k - 1 - j) else acc.testBit (j - k) := by
  induction k with
  | zero => intro i acc j; simp [BitReader.peekBitsPadAux]
  | succ k ih =>
    intro i acc j
    simp only [BitReader.peekBitsPadAux, ih]
    rcases Nat.lt_or_ge j k with hj | hj
    · simp only [hj, ↓reduceIte, show j < k + 1 by omega]; congr 1; omega
    · simp only [show ¬ j < k by omega, ↓reduceIte]
      by_cases hjk : j = k
      · subst hjk
        simp only [show j < j + 1 by omega, ↓reduceIte, Nat.sub_self, Nat.testBit_zero]
        have : i + (j + 1) - 1 - j = i := by omega
        rw [this]; cases b.bitAtPad i <;> simp <;> omega
      · simp only [show ¬ j < k + 1 by omega, ↓reduceIte]
        obtain ⟨m, hm⟩ : ∃ m, j - k = m + 1 := ⟨j - k - 1, by omega⟩
        rw [hm, Nat.testBit_succ, show j - (k + 1) = m by omega]
        congr 1; cases b.bitAtPad i <;> simp <;> omega

/-- Bit `t` of `byteOr0 b i`: for `t < 8`, the bit at absolute position `8i + 7 − t`. -/
private theorem testBit_byteOr0 (b : BitReader) (i t : Nat) :
    (JBIG2.Mmr.byteOr0 b i).toNat.testBit t = (decide (t < 8) && b.bitAtPad (8 * i + (7 - t))) := by
  unfold JBIG2.Mmr.byteOr0 BitReader.bitAtPad
  by_cases ht : t < 8
  · by_cases hi : i < b.stop
    · rw [dite_eq_left hi, dite_eq_left (by omega), UInt8.toNat_toUInt64]
      have e1 : (8 * i + (7 - t)) / 8 = i := by omega
      have e2 : 7 - (8 * i + (7 - t)) % 8 = t := by omega
      simp only [e1, e2, bitOf_eq _ _ ht, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true ht,
        Bool.true_and]
      by_cases hX : (b.data.get i (by have := b.stop_le; omega)).toNat / 2 ^ t % 2 = 1 <;> simp [hX]
    · rw [dite_eq_right hi, dite_eq_right (by omega)]; simp
  · simp only [decide_eq_false ht, Bool.false_and]
    split
    · rw [UInt8.toNat_toUInt64]
      apply Nat.testBit_lt_two_pow
      have := (b.data.get i (by have := b.stop_le; omega)).toNat_lt
      have : 2 ^ 8 ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · simp

/-- Bits of a left shift by `y < 64`, within 64 bits. -/
private theorem testBit_shl' (x y : UInt64) (q : Nat) (hy : y.toNat < 64) :
    ((x <<< y).toNat).testBit q =
      (decide (q < 64) && decide (y.toNat ≤ q) && x.toNat.testBit (q - y.toNat)) := by
  rw [UInt64.toNat_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
    Nat.mod_eq_of_lt hy, Bool.and_assoc]

/-- The 32-bit window of `peekPad` (four bytes from byte `i`): bit `q < 32` (least
significant first) is the bit at absolute position `8i + 31 − q`, zero past the end. -/
private theorem testBit_window (b : BitReader) (i q : Nat) :
    ((JBIG2.Mmr.byteOr0 b i <<< 24) ||| (JBIG2.Mmr.byteOr0 b (i + 1) <<< 16) |||
      (JBIG2.Mmr.byteOr0 b (i + 2) <<< 8) ||| JBIG2.Mmr.byteOr0 b (i + 3)).toNat.testBit q =
      (decide (q < 32) && b.bitAtPad (8 * i + (31 - q))) := by
  simp only [UInt64.toNat_or, Nat.testBit_or, testBit_shl' _ _ _ (by decide : (24 : UInt64).toNat < 64),
    testBit_shl' _ _ _ (by decide : (16 : UInt64).toNat < 64),
    testBit_shl' _ _ _ (by decide : (8 : UInt64).toNat < 64), testBit_byteOr0,
    show (24 : UInt64).toNat = 24 from rfl, show (16 : UInt64).toNat = 16 from rfl,
    show (8 : UInt64).toNat = 8 from rfl]
  rcases (show q < 8 ∨ (8 ≤ q ∧ q < 16) ∨ (16 ≤ q ∧ q < 24) ∨ (24 ≤ q ∧ q < 32) ∨ 32 ≤ q by omega)
    with h | h | h | h | h
  · simp [show q < 64 by omega, show ¬ 24 ≤ q by omega, show ¬ 16 ≤ q by omega,
      show ¬ 8 ≤ q by omega, show q < 32 by omega, h]
    congr 1; omega
  · simp [show q < 64 by omega, show ¬ 24 ≤ q by omega, show ¬ 16 ≤ q by omega,
      show 8 ≤ q by omega, show q - 8 < 8 by omega, show ¬ q < 8 by omega, show q < 32 by omega]
    congr 1; omega
  · simp [show q < 64 by omega, show ¬ 24 ≤ q by omega, show 16 ≤ q by omega,
      show q - 16 < 8 by omega, show ¬ q - 8 < 8 by omega, show ¬ q < 8 by omega,
      show q < 32 by omega, show 8 ≤ q by omega]
    congr 1; omega
  · simp [show q < 64 by omega, show 24 ≤ q by omega, show q - 24 < 8 by omega,
      show ¬ q - 16 < 8 by omega, show ¬ q - 8 < 8 by omega, show ¬ q < 8 by omega,
      show q < 32 by omega, show 8 ≤ q by omega, show 16 ≤ q by omega]
    congr 1; omega
  · simp [show ¬ q - 24 < 8 by omega,
      show ¬ q - 16 < 8 by omega, show ¬ q - 8 < 8 by omega, show ¬ q < 8 by omega,
      show ¬ q < 32 by omega]

/-- **`peekPad` is the zero-padded lookahead** (`peekBitsPad`) for `k ≤ 25`. -/
theorem peekPad_eq (b : BitReader) (k : Nat) (hk : k ≤ 25) :
    JBIG2.Mmr.peekPad b k = b.peekBitsPad k := by
  apply Nat.eq_of_testBit_eq
  intro j
  unfold JBIG2.Mmr.peekPad BitReader.peekBitsPad
  rw [testBit_peekBitsPadAux, UInt64.toNat_and, Nat.testBit_and, UInt64.toNat_shiftRight,
    Nat.testBit_shiftRight, testBit_window]
  have hm : (1 <<< k.toUInt64 - 1 : UInt64).toNat = 2 ^ k - 1 := by
    rw [UInt64.toNat_sub, UInt64.toNat_shiftLeft]
    have h1 : k.toUInt64.toNat % 64 = k := by simp; omega
    rw [h1]
    simp only [UInt64.toNat_one, Nat.one_shiftLeft]
    have h2 : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
    have h3 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [Nat.mod_eq_of_lt h2]
    generalize 2 ^ k = P at h2 h3
    omega
  have hs : (32 - b.bpos % 8 - k).toUInt64.toNat % 64 = 32 - b.bpos % 8 - k := by simp; omega
  rw [hm, hs, Nat.testBit_two_pow_sub_one]
  by_cases hj : j < k
  · simp only [hj, decide_true, Bool.and_true, ↓reduceIte, show 32 - b.bpos % 8 - k + j < 32 by omega,
      Bool.true_and]
    congr 1; omega
  · simp [hj]


/-! ## Readers, errors and results -/

/-- The fast decoder's error for a spec error: the offset is shifted by the start byte `p`
(the spec counts from the start of its bit list, the fast decoder from the buffer's). -/
def shiftE (p : Nat) (e : Error) : Error := { e with offset := e.offset + p }

/-- The reader `b` reads a spec input of `total` bits that started at byte `p` of the same
buffer and range: `p` lies before `b`'s position, and the range ends `total` bits after it. -/
def Base (p total : Nat) (b : BitReader) : Prop := 8 * p ≤ b.bpos ∧ total + 8 * p = 8 * b.stop

/-- `b'` is `b` moved forward: same buffer and end, position not before `b`'s. -/
def Fwd (b b' : BitReader) : Prop := b'.data = b.data ∧ b'.stop = b.stop ∧ b.bpos ≤ b'.bpos

/-- Related results: both succeed with related values (`R fast spec`), or both fail and the
fast error is the spec error with its offset shifted by `p`. -/
def ERel {α β : Type} (p : Nat) (R : α → β → Prop) : Except Error α → Except Error β → Prop
  | .ok a, .ok b => R a b
  | .error e, .error e' => e = shiftE p e'
  | _, _ => False

/-- `Fwd` is reflexive. -/
theorem Fwd.refl (b : BitReader) : Fwd b b := ⟨rfl, rfl, Nat.le_refl _⟩

/-- `Fwd` is transitive. -/
theorem Fwd.trans {b1 b2 b3 : BitReader} (h1 : Fwd b1 b2) (h2 : Fwd b2 b3) : Fwd b1 b3 :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, Nat.le_trans h1.2.2 h2.2.2⟩

/-- Moving forward keeps the base. -/
theorem Base.fwd {p total : Nat} {b b' : BitReader} (h : Base p total b) (hf : Fwd b b') :
    Base p total b' := ⟨Nat.le_trans h.1 hf.2.2, by rw [hf.2.1]; exact h.2⟩

/-- The fast offset `bpos / 8` is the spec offset plus `p`. -/
private theorem offset_base {p total : Nat} {b : BitReader} (h : Base p total b) :
    offsetOf total b.remBits + p = b.bpos / 8 := by
  have hl := BitReader.length_remBits b
  have := b.bpos_le
  obtain ⟨h1, h2⟩ := h
  simp only [offsetOf, hl, BitReader.bitsLeft]
  omega

/-- Shifting a spec error made at the position of `b`. -/
private theorem shiftE_truncated {p total : Nat} {b : BitReader} (h : Base p total b) :
    shiftE p (Error.truncated .mmr (offsetOf total b.remBits)) = Error.truncated .mmr (b.bpos / 8) := by
  simp [shiftE, Error.truncated, offset_base h]

/-- Shifting a spec error made at the position of `b`. -/
private theorem shiftE_malformed {p total : Nat} {b : BitReader} (h : Base p total b) (a : Nat) :
    shiftE p (Error.malformed .mmr (offsetOf total b.remBits) (a := a)) =
      Error.malformed .mmr (b.bpos / 8) (a := a) := by
  simp [shiftE, Error.malformed, offset_base h]

/-- The remaining bits of a reader moved forward are a suffix of the old ones. -/
private theorem remBits_fwd {b b' : BitReader} (h : Fwd b b') :
    b'.remBits = b.remBits.drop (b'.bpos - b.bpos) := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [BitReader.remBits, List.drop_take, List.drop_drop, h1, h2]
  have e1 : b.bpos + (b'.bpos - b.bpos) = b'.bpos := by omega
  have e2 : 8 * b.stop - b.bpos - (b'.bpos - b.bpos) = 8 * b.stop - b'.bpos := by omega
  rw [e1, e2]

/-- `advance` moves forward and drops the bits it skips. -/
private theorem advance_spec (b : BitReader) (n : Nat) (h : b.bpos + n ≤ 8 * b.stop) :
    Fwd b (JBIG2.Mmr.advance b n h) ∧ (JBIG2.Mmr.advance b n h).remBits = b.remBits.drop n := by
  have hf : Fwd b (JBIG2.Mmr.advance b n h) := ⟨rfl, rfl, by simp [JBIG2.Mmr.advance]⟩
  refine ⟨hf, ?_⟩
  rw [remBits_fwd hf]; simp [JBIG2.Mmr.advance]

/-- Bit `j` of the remaining bits is `bitAtPad (bpos + j)`. -/
private theorem getElem_remBits (b : BitReader) (j : Nat) (hj : j < b.remBits.length) :
    b.remBits[j] = b.bitAtPad (b.bpos + j) := by
  have hl := BitReader.length_remBits b
  have hs := b.stop_le
  simp only [BitReader.bitsLeft] at hl
  have hlt : b.bpos + j < 8 * b.stop := by omega
  simp only [BitReader.remBits, List.getElem_take, List.getElem_drop, BitReader.bitAtPad,
    dite_eq_left hlt]
  rw [getElem_bitsOf]

/-- The slow path's window is the first `k` remaining bits. -/
private theorem nextBits_eq (b : BitReader) (k : Nat) (hk : k ≤ b.bitsLeft) :
    JBIG2.Mmr.nextBits b k = b.remBits.take k := by
  have hl := BitReader.length_remBits b
  apply List.ext_getElem
  · simp [JBIG2.Mmr.nextBits]; omega
  · intro j h1 h2
    simp only [JBIG2.Mmr.nextBits, List.getElem_map, List.getElem_range, List.getElem_take]
    rw [getElem_remBits]

/-! ## Code reads -/

/-- `find?` on the first `W` bits is `lookup` on all of them, for codes of at most `W` bits. -/
private theorem find_lookup {α : Type} (t : List (List Bool × α)) (W : Nat) (bits : List Bool)
    (ht : ∀ e ∈ t, e.1.length ≤ W) :
    (JBIG2.Mmr.CodeTable.find? t (bits.take W)).map (fun x => (x.1, bits.drop x.2)) =
      lookup t bits := by
  induction t with
  | nil => rfl
  | cons e t ih =>
    have he : e.1 <+: bits.take W ↔ e.1 <+: bits := by
      rw [List.prefix_take_iff]
      exact ⟨fun h => h.1, fun h => ⟨h, ht e (List.mem_cons_self ..)⟩⟩
    simp only [JBIG2.Mmr.CodeTable.find?, lookup, List.findSome?_cons] at ih ⊢
    by_cases hp : e.1 <+: bits
    · simp [hp, he.mpr hp]
    · simp only [hp, he, ↓reduceIte]
      exact ih (fun e' h' => ht e' (List.mem_cons_of_mem _ h'))

/-- A hit of `find?` names a code no longer than the window. -/
private theorem find_some_le {α : Type} (t : List (List Bool × α)) (bits : List Bool) {v : α} {n : Nat}
    (h : JBIG2.Mmr.CodeTable.find? t bits = some (v, n)) : n ≤ bits.length := by
  induction t with
  | nil => simp [JBIG2.Mmr.CodeTable.find?] at h
  | cons e t ih =>
    simp only [JBIG2.Mmr.CodeTable.find?, List.findSome?_cons] at h ih
    by_cases hp : e.1 <+: bits
    · simp only [hp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]; exact hp.length_le
    · simp only [hp, ↓reduceIte] at h; exact ih h

/-- `lookup` fails exactly when no code is a prefix. -/
private theorem lookup_none_iff {α : Type} (t : List (List Bool × α)) (bits : List Bool) :
    lookup t bits = none ↔ ∀ e ∈ t, ¬ e.1 <+: bits := by
  simp only [lookup, List.findSome?_eq_none_iff]
  constructor
  · intro h e he hp; have := h e he; simp [hp] at this
  · intro h e he; simp [h e he]

/-- What a lookup table needs for `readCode` to be the spec's: a prefix-free code list, every
code within the width, the width within `peekPad`'s 25 bits. -/
structure Good {α : Type} (t : JBIG2.Mmr.CodeTable α) : Prop where
  /-- The codes are prefix-free. -/
  pf : PrefixFree t.codes
  /-- Every code fits the width. -/
  len : ∀ e ∈ t.codes, e.1.length ≤ t.width
  /-- `peekPad` reads the window. -/
  w25 : t.width ≤ 25

/-- **The slow path is the spec's `readCode`**. -/
private theorem slowCode_rel {α : Type} {t : JBIG2.Mmr.CodeTable α} (ht : Good t) (kind : Nat)
    {p total : Nat} {b : BitReader} (hb : Base p total b) :
    ERel p (fun (x : α × BitReader) (y : α × List Bool) =>
        x.1 = y.1 ∧ x.2.remBits = y.2 ∧ Fwd b x.2)
      (JBIG2.Mmr.slowCode t kind b) (readCode t.codes kind total b.remBits) := by
  have hl := BitReader.length_remBits b
  have hw : JBIG2.Mmr.nextBits b (min t.width b.bitsLeft) = b.remBits.take t.width := by
    rw [nextBits_eq _ _ (Nat.min_le_right _ _)]
    rcases Nat.le_total t.width b.bitsLeft with h | h
    · rw [Nat.min_eq_left h]
    · rw [Nat.min_eq_right h, List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
  have hfl := find_lookup t.codes t.width b.remBits ht.len
  unfold JBIG2.Mmr.slowCode readCode
  simp only [hw]
  cases hf : JBIG2.Mmr.CodeTable.find? t.codes (b.remBits.take t.width) with
  | some x =>
    obtain ⟨v, n⟩ := x
    rw [hf] at hfl
    simp only [Option.map_some] at hfl
    rw [← hfl]
    have hn := find_some_le _ _ hf
    simp only [List.length_take] at hn
    have hn' : b.bpos + n ≤ 8 * b.stop := by
      simp only [BitReader.bitsLeft] at hl; have := b.bpos_le; omega
    dsimp only
    rw [dite_eq_left hn']
    obtain ⟨h1, h2⟩ := advance_spec b n hn'
    exact ⟨rfl, h2, h1⟩
  | none =>
    rw [hf] at hfl
    simp only [Option.map_none] at hfl
    rw [← hfl]
    have hno := (lookup_none_iff _ _).mp hfl.symm
    have hany : (t.codes.any fun e => decide (b.remBits.take t.width <+: e.1)) =
        (t.codes.any fun e => decide (b.remBits <+: e.1)) := by
      rcases Nat.le_total b.remBits.length t.width with h | h
      · rw [List.take_of_length_le h]
      · have e1 : (t.codes.any fun e => decide (b.remBits.take t.width <+: e.1)) = false := by
          rw [List.any_eq_false]
          intro e he hp
          simp only [decide_eq_true_eq] at hp
          have h1 := hp.length_le
          simp only [List.length_take, Nat.min_eq_left h] at h1
          have h2 := ht.len e he
          have : e.1 = b.remBits.take t.width := by
            have := List.prefix_iff_eq_take.mp hp
            rw [this, List.take_of_length_le (by simp; omega)]
          exact hno e he (by rw [this]; exact List.take_prefix _ _)
        have e2 : (t.codes.any fun e => decide (b.remBits <+: e.1)) = false := by
          rw [List.any_eq_false]
          intro e he hp
          simp only [decide_eq_true_eq] at hp
          have h1 := hp.length_le
          have h2 := ht.len e he
          -- `remBits` longer than the width cannot be a prefix of a code
          by_cases hlt : b.remBits.length ≤ t.width
          · have : b.remBits.length = t.width := by omega
            have heq : b.remBits = e.1 := by
              have := List.prefix_iff_eq_take.mp hp
              rw [this, List.take_of_length_le (by omega)]
            exact hno e he (by rw [← heq]; exact List.prefix_refl _)
          · omega
        rw [e1, e2]
    rw [hany]
    dsimp only
    split
    · simp only [ERel, shiftE_truncated hb]
    · simp only [ERel, shiftE_malformed hb]

/-- **`readCode` is the spec's `readCode`** on the remaining bits: the same value and the
remaining bits after the code, or the same error with the offset shifted. -/
theorem readCode_rel {α : Type} {t : JBIG2.Mmr.CodeTable α} (ht : Good t) (kind : Nat)
    {p total : Nat} {b : BitReader} (hb : Base p total b) :
    ERel p (fun (x : α × BitReader) (y : α × List Bool) =>
        x.1 = y.1 ∧ x.2.remBits = y.2 ∧ Fwd b x.2)
      (JBIG2.Mmr.readCode t kind b) (readCode t.codes kind total b.remBits) := by
  unfold JBIG2.Mmr.readCode
  simp only
  split
  · rename_i hi
    split
    · rename_i v n he
      split
      · rename_i hn
        have hok := t.entries_ok _ hi v n he
        obtain ⟨hnW, c, hc, hcl, hcv⟩ := hok
        rw [peekPad_eq _ _ ht.w25, BitReader.peekBitsPad_eq] at hcv
        generalize hX : (b.remBits ++ List.replicate t.width false).take t.width = X at hcv
        have hXl : X.length = t.width := by rw [← hX]; simp
        have hdiv := JBIG2.Spec.HuffmanEquiv.bitsToNat_take_div X n (by omega)
        rw [hXl] at hdiv
        rw [hdiv] at hcv
        have hcX : c = X.take n :=
          JBIG2.Spec.HuffmanEquiv.bitsToNat_inj (by simp; omega) hcv
        have hl := BitReader.length_remBits b
        have hrb : b.remBits.take n = c := by
          rw [hcX, ← hX, JBIG2.Spec.HuffmanEquiv.take_window _ hnW,
            List.take_append_of_le_length (by simp only [BitReader.bitsLeft] at hl; omega)]
        have hsplit : b.remBits = c ++ b.remBits.drop n := by
          rw [← hrb, List.take_append_drop]
        have hlk : lookup t.codes b.remBits = some (v, b.remBits.drop n) := by
          rw [hsplit, lookup_of_mem ht.pf hc, ← hsplit]
        unfold readCode
        rw [hlk]
        obtain ⟨h1, h2⟩ := advance_spec b n hn
        exact ⟨rfl, h2, h1⟩
      · exact slowCode_rel ht kind hb
    · exact slowCode_rel ht kind hb
  · exact slowCode_rel ht kind hb

/-- The mode table is good. -/
private theorem good_modeTable : Good JBIG2.Mmr.modeTable where
  pf := modeCodes_prefixFree
  len := by
    intro e he
    have := code_lengths.1
    rw [List.all_eq_true] at this
    have := this e he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.2
  w25 := by decide

/-- The run tables are good. -/
private theorem good_runTable (black : Bool) : Good (JBIG2.Mmr.runTable black) := by
  cases black
  · refine ⟨whiteCodes_prefixFree, ?_, by decide⟩
    intro e he
    have := code_lengths.2.1
    rw [List.all_eq_true] at this
    have := this e he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.2
  · refine ⟨blackCodes_prefixFree, ?_, by decide⟩
    intro e he
    have := code_lengths.2.2
    rw [List.all_eq_true] at this
    have := this e he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.2

/-- **`readRun` is the spec's `readRun`** (the accumulator adds on), same fuel. -/
theorem readRun_rel (black : Bool) {p total : Nat} (fuel : Nat) :
    ∀ (b : BitReader) (acc : Nat), Base p total b →
      ERel p (fun (x : Nat × BitReader) (y : Nat × List Bool) =>
          x.1 = acc + y.1 ∧ x.2.remBits = y.2 ∧ Fwd b x.2)
        (JBIG2.Mmr.readRun black fuel b acc) (readRun black total fuel b.remBits) := by
  induction fuel with
  | zero =>
    intro b acc hb
    simp only [JBIG2.Mmr.readRun, readRun, ERel, shiftE_malformed hb]
  | succ fuel ih =>
    intro b acc hb
    have h := readCode_rel (good_runTable black) 2 hb
    rw [JBIG2.Mmr.runTable_codes] at h
    simp only [JBIG2.Mmr.readRun, readRun]
    revert h
    cases JBIG2.Mmr.readCode (JBIG2.Mmr.runTable black) 2 b with
    | error e =>
      cases readCode (runCodes black) 2 total b.remBits with
      | error e' => intro h; exact h
      | ok y => intro h; exact h.elim
    | ok x =>
      cases hs : readCode (runCodes black) 2 total b.remBits with
      | error e' => intro h; exact h.elim
      | ok y =>
        intro h
        obtain ⟨v, b'⟩ := x
        obtain ⟨v', rest⟩ := y
        obtain ⟨h1, h2, h3⟩ := h
        simp only at h1 h2 h3
        subst h1 h2
        simp only
        split
        · exact ⟨rfl, rfl, h3⟩
        · have := ih b' (acc + v) (hb.fwd h3)
          revert this
          cases JBIG2.Mmr.readRun black fuel b' (acc + v) with
          | error e =>
            cases readRun black total fuel b'.remBits with
            | error e' => intro h; exact h
            | ok y => intro h; exact h.elim
          | ok x =>
            cases readRun black total fuel b'.remBits with
            | error e' => intro h; exact h.elim
            | ok y =>
              intro h
              obtain ⟨g1, g2, g3⟩ := h
              exact ⟨by rw [g1]; omega, g2, h3.trans g3⟩


/-! ## The reference row: changing elements -/

/-- The pixel before column `x` of a row with pixels `f` (white before column 0). -/
def prevPx (f : Nat → Bool) (x : Nat) : Bool := if x = 0 then false else f (x - 1)

/-- Column `x` is a changing element: its pixel differs from the one before it. -/
def isChg (f : Nat → Bool) (x : Nat) : Bool := f x != prevPx f x

/-- The changing elements of a row of width `w` with pixels `f`, from column `s` on. -/
def chgFrom (f : Nat → Bool) (w s : Nat) : List Nat := (List.range' s (w - s)).filter (isChg f)

/-- One step of `chgFrom`. -/
private theorem chgFrom_lt (f : Nat → Bool) {w s : Nat} (h : s < w) :
    chgFrom f w s = if isChg f s then s :: chgFrom f w (s + 1) else chgFrom f w (s + 1) := by
  unfold chgFrom
  rw [show w - s = (w - (s + 1)) + 1 by omega, List.range'_succ, List.filter_cons]

/-- No changing elements at or past the width. -/
private theorem chgFrom_ge (f : Nat → Bool) {w s : Nat} (h : w ≤ s) : chgFrom f w s = [] := by
  unfold chgFrom; rw [show w - s = 0 by omega]; rfl

/-- `prevPx` one column on. -/
private theorem prevPx_succ (f : Nat → Bool) (x : Nat) : prevPx f (x + 1) = f x := by
  simp [prevPx]

/-- The elements of `chgFrom` lie in `[s, w)`. -/
private theorem mem_chgFrom {f : Nat → Bool} {w s x : Nat} (h : x ∈ chgFrom f w s) : s ≤ x ∧ x < w := by
  unfold chgFrom at h
  have := (List.mem_filter.mp h).1
  rw [List.mem_range'] at this
  omega

/-- `chgFrom` is strictly increasing. -/
private theorem chgFrom_sorted (f : Nat → Bool) (w s : Nat) : (chgFrom f w s).Pairwise (· < ·) :=
  (List.pairwise_lt_range' (s := s) (n := w - s) 1 (by decide)).filter _

/-- **The first changing element from `s`** is `s` plus the run of pixels equal to the one
before `s` (the spec's `firstDiff`), or `w`. -/
private theorem headD_chgFrom (f : Nat → Bool) (w : Nat) : ∀ n s, w - s = n → s ≤ w →
    (chgFrom f w s).headD w = s + firstDiff (prevPx f s) ((List.range' s (w - s)).map f) := by
  intro n
  induction n with
  | zero =>
    intro s hn hs
    rw [chgFrom_ge f (by omega), hn]
    simp [firstDiff]; omega
  | succ n ih =>
    intro s hn hs
    rw [chgFrom_lt f (by omega), hn, List.range'_succ, List.map_cons]
    simp only [firstDiff]
    by_cases he : f s = prevPx f s
    · have hc : isChg f s = false := by simp [isChg, he]
      rw [hc, ite_eq_right (by simp), ite_eq_left he]
      have := ih (s + 1) (by omega) (by omega)
      rw [prevPx_succ, he, show w - (s + 1) = n by omega] at this
      rw [this]; omega
    · have hc : isChg f s = true := by simp [isChg, he]
      rw [hc, ite_eq_left rfl, ite_eq_right he]
      simp

/-- **Parity**: element `j` of `chgFrom f w s` starts a run of the colour opposite to the
pixel before `s` when `j` is even. -/
private theorem parity_chgFrom (f : Nat → Bool) (w : Nat) : ∀ n s, w - s = n →
    ∀ j x, (chgFrom f w s)[j]? = some x → f x = (if j % 2 = 0 then !prevPx f s else prevPx f s) := by
  intro n
  induction n with
  | zero => intro s hn j x h; rw [chgFrom_ge f (by omega)] at h; simp at h
  | succ n ih =>
    intro s hn j x h
    rw [chgFrom_lt f (by omega)] at h
    by_cases hc : isChg f s = true
    · rw [ite_eq_left hc] at h
      have hne : f s = !prevPx f s := by
        revert hc; simp only [isChg]; cases f s <;> cases prevPx f s <;> decide
      cases j with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; simpa using hne
      | succ j =>
        simp only [List.getElem?_cons_succ] at h
        rw [ih (s + 1) (by omega) j x h, prevPx_succ, hne]
        cases prevPx f s <;> by_cases hj : j % 2 = 0 <;> simp [hj] <;> omega
    · rw [ite_eq_right hc] at h
      have he : f s = prevPx f s := by
        revert hc; simp only [isChg]; cases f s <;> cases prevPx f s <;> decide
      rw [ih (s + 1) (by omega) j x h, prevPx_succ, he]

/-- The changing elements before and after column `x + 1`. -/
private theorem chgFrom_split (f : Nat → Bool) {w x : Nat} (hx : x < w) :
    chgFrom f w 0 = (List.range' 0 (x + 1)).filter (isChg f) ++ chgFrom f w (x + 1) := by
  unfold chgFrom
  rw [← List.filter_append]
  have : List.range' 0 (w - 0) = List.range' 0 (x + 1) ++ List.range' (x + 1) (w - (x + 1)) := by
    rw [show w - 0 = (x + 1) + (w - (x + 1)) by omega, ← List.range'_append]; simp
  rw [this]

/-- `k` is the first index of `l` whose element exceeds `x` (or `l.length`). -/
def FirstAbove (l : List Nat) (x k : Nat) : Prop :=
  k ≤ l.length ∧ (∀ j (hj : j < l.length), j < k → l[j] ≤ x) ∧ (∀ hk : k < l.length, x < l[k])

/-- The first index above `x` is unique. -/
private theorem FirstAbove.unique {l : List Nat} {x k k' : Nat} (h : FirstAbove l x k)
    (h' : FirstAbove l x k') : k = k' := by
  rcases Nat.lt_trichotomy k k' with hlt | heq | hgt
  · have h1 := h.2.2 (by have := h'.1; omega)
    have h2 := h'.2.1 k (by have := h'.1; omega) hlt
    omega
  · exact heq
  · have h1 := h'.2.2 (by have := h.1; omega)
    have h2 := h.2.1 k' (by have := h.1; omega) hgt
    omega

/-- The row with pixels `f` as the spec's `List Bool`. -/
def rowList (f : Nat → Bool) (w : Nat) : List Bool := (List.range w).map f

/-- A pixel of `rowList`. -/
private theorem pixel_rowList (f : Nat → Bool) {w x : Nat} (hx : x < w) : pixel (rowList f w) x = f x := by
  simp [pixel, rowList, List.getD_eq_getElem?_getD, List.getElem?_range hx]

/-- `rowList` has `w` pixels. -/
private theorem length_rowList (f : Nat → Bool) (w : Nat) : (rowList f w).length = w := by simp [rowList]

/-- The spec's `nextChange` from the imaginary start is the first changing element. -/
private theorem nextChange_none (f : Nat → Bool) (w : Nat) :
    nextChange (rowList f w) w none = (chgFrom f w 0).headD w := by
  rw [headD_chgFrom f w _ 0 rfl (Nat.zero_le _)]
  simp only [nextChange, rowList, List.range_eq_range', prevPx, Nat.sub_zero, ↓reduceIte,
    Nat.zero_add]
  rw [List.take_of_length_le (by simp)]

/-- The spec's `nextChange` from a column `x < w` is the first changing element after `x`. -/
private theorem nextChange_some (f : Nat → Bool) {w x : Nat} (hx : x < w) :
    nextChange (rowList f w) w (some x) = (chgFrom f w (x + 1)).headD w := by
  rw [headD_chgFrom f w _ (x + 1) rfl (by omega), prevPx_succ]
  simp only [nextChange, ite_eq_left hx, List.take_of_length_le (Nat.le_of_eq (length_rowList f w)),
    pixel_rowList f hx]
  simp only [rowList, List.range_eq_range', ← List.map_drop, List.drop_range', Nat.zero_add,
    Nat.mul_one]

/-- **`nextChange` by index**: from a column `x < w`, the element at the first index above
`x` (or `w`). -/
private theorem nextChange_index (f : Nat → Bool) {w x k : Nat} (hx : x < w)
    (hk : FirstAbove (chgFrom f w 0) x k) :
    nextChange (rowList f w) w (some x) = (chgFrom f w 0).getD k w := by
  rw [nextChange_some f hx]
  have hs := chgFrom_split f hx
  generalize hA : (List.range' 0 (x + 1)).filter (isChg f) = A at hs
  have hA' : FirstAbove (chgFrom f w 0) x A.length := by
    refine ⟨by rw [hs]; simp, ?_, ?_⟩
    · intro j hj hjA
      have : (chgFrom f w 0)[j] = A[j] := by simp only [hs, List.getElem_append_left hjA]
      rw [this]
      subst hA
      have hm := List.getElem_mem hjA
      have := (List.mem_filter.mp hm).1
      rw [List.mem_range'] at this
      omega
    · intro hk'
      have : (chgFrom f w 0)[A.length] = (chgFrom f w (x + 1))[0]'(by
          have := hk'; rw [hs] at this; simp at this; omega) := by
        simp only [hs, List.getElem_append_right (Nat.le_refl _), Nat.sub_self]
      rw [this]
      exact (mem_chgFrom (List.getElem_mem _)).1
  rw [hk.unique hA', hs, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self]
  cases chgFrom f w (x + 1) <;> rfl

/-- At a changing element, the next one is the element after it. -/
private theorem firstAbove_at {l : List Nat} (hl : l.Pairwise (· < ·)) {k : Nat} (hk : k < l.length) :
    FirstAbove l l[k] (k + 1) := by
  rw [List.pairwise_iff_getElem] at hl
  refine ⟨by omega, ?_, ?_⟩
  · intro j hj hjk
    rcases Nat.lt_or_ge j k with h | h
    · exact Nat.le_of_lt (hl j k hj hk h)
    · have : j = k := by omega
      subst this; exact Nat.le_refl _
  · intro h; exact hl k (k + 1) hk h (by omega)

/-- `seekAbove` finds the first index above `x`, from a start before which every element
is `≤ x`. -/
private theorem seekAbove_spec (C : Array Nat) (x : Nat) : ∀ fuel k, k ≤ C.size →
    (∀ j (hj : j < C.size), j < k → C[j] ≤ x) → C.size - k < fuel →
    FirstAbove C.toList x (JBIG2.Mmr.seekAbove C x fuel k) := by
  intro fuel
  induction fuel with
  | zero => intro k _ _ h; omega
  | succ fuel ih =>
    intro k hk hb hf
    simp only [JBIG2.Mmr.seekAbove]
    split
    · rename_i hlt
      split
      · rename_i hle
        apply ih (k + 1) (by omega) _ (by omega)
        intro j hj hjk
        rcases Nat.lt_or_ge j k with h | h
        · exact hb j hj h
        · have : j = k := by omega
          subst this; exact hle
      · rename_i hgt
        refine ⟨by simp; omega, fun j hj hjk => by simpa using hb j (by simpa using hj) hjk,
          fun _ => by simpa using Nat.lt_of_not_le hgt⟩
    · rename_i hge
      have : k = C.size := by omega
      subst this
      refine ⟨by simp, fun j hj hjk => by simpa using hb j (by simpa using hj) hjk,
        fun h => by simp at h⟩

/-- **`firstAbove` finds the first index above `x`** on an increasing array, whatever the
hint. -/
private theorem firstAbove_spec (C : Array Nat) (hC : C.toList.Pairwise (· < ·)) (x hint : Nat) :
    FirstAbove C.toList x (JBIG2.Mmr.firstAbove C x hint) := by
  unfold JBIG2.Mmr.firstAbove
  simp only
  apply seekAbove_spec
  · split
    · split
      · rename_i h _; exact h.2
      · exact Nat.zero_le _
    · exact Nat.zero_le _
  · split
    · rename_i h
      split
      · rename_i hle
        intro j hj hjk
        rw [List.pairwise_iff_getElem] at hC
        rcases Nat.lt_or_ge j (hint - 1) with h' | h'
        · have := hC j (hint - 1) (by simpa using hj) (by simp; omega) h'
          simp only [Array.getElem_toList] at this
          omega
        · have : j = hint - 1 := by omega
          subst this; exact hle
      · intro j _ h; omega
    · intro j _ h; omega
  · split <;> (try split) <;> omega

/-- `Array.getD` through the list. -/
private theorem array_getD (C : Array Nat) (i d : Nat) : C.getD i d = C.toList.getD i d := by
  unfold Array.getD
  rw [List.getD_eq_getElem?_getD]
  split
  · rename_i h; simp [h]
  · rename_i h; simp [h]

/-- **`refB1B2` computes the spec's `b1` and `b2`** on the reference row with pixels `f`,
whose changing elements are `C`, for any hint. -/
theorem refB1B2_spec (f : Nat → Bool) (w : Nat) (C : Array Nat) (hC : C.toList = chgFrom f w 0)
    (a0 : Nat) (start black : Bool) (ha : start = false → a0 < w) (hint : Nat) :
    (JBIG2.Mmr.refB1B2 C w a0 start black hint).1 =
        b1 (rowList f w) w (if start then none else some a0) black ∧
      (JBIG2.Mmr.refB1B2 C w a0 start black hint).2.1 =
        b2 (rowList f w) w (if start then none else some a0) black := by
  have hFA : start = false → FirstAbove (chgFrom f w 0) a0 (JBIG2.Mmr.firstAbove C a0 hint) := by
    intro _; rw [← hC]; exact firstAbove_spec C (by rw [hC]; exact chgFrom_sorted f w 0) a0 hint
  have hlt : ∀ j x, (chgFrom f w 0)[j]? = some x → x < w :=
    fun j x h => (mem_chgFrom (List.mem_of_getElem? h)).2
  have hpar : ∀ j x, (chgFrom f w 0)[j]? = some x → f x = (j % 2 == 0) := by
    intro j x h
    rw [parity_chgFrom f w _ 0 rfl j x h]
    simp only [prevPx, ↓reduceIte]
    by_cases h : j % 2 = 0 <;> simp [h]
  have hnext : ∀ j x, (chgFrom f w 0)[j]? = some x →
      nextChange (rowList f w) w (some x) = (chgFrom f w 0).getD (j + 1) w := by
    intro j x h
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp h
    exact nextChange_index f (hlt j _ h) (firstAbove_at (chgFrom_sorted f w 0) hj)
  have hx : nextChange (rowList f w) w (if start then none else some a0) =
      (chgFrom f w 0).getD (if start then 0 else JBIG2.Mmr.firstAbove C a0 hint) w := by
    cases start
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact nextChange_index f (ha rfl) (hFA rfl)
    · simp only [↓reduceIte]
      rw [nextChange_none]
      cases chgFrom f w 0 <;> rfl
  simp only [JBIG2.Mmr.refB1B2, array_getD, ← Array.length_toList, hC]
  generalize (if start then 0 else JBIG2.Mmr.firstAbove C a0 hint) = k at hx ⊢
  generalize hb1 : b1 (rowList f w) w (if start then none else some a0) black = B1
  have hB1 : (chgFrom f w 0).getD (if k < (chgFrom f w 0).length && (k % 2 == 0) == black
      then k + 1 else k) w = B1 := by
    rw [← hb1]
    simp only [b1, hx]
    cases hk : (chgFrom f w 0)[k]? with
    | some x =>
      obtain ⟨hkl, -⟩ := List.getElem?_eq_some_iff.mp hk
      have hgx : (chgFrom f w 0).getD k w = x := by rw [List.getD_eq_getElem?_getD, hk]; rfl
      rw [hgx, pixel_rowList f (hlt k x hk), hpar k x hk]
      by_cases hc : (k % 2 == 0) = black
      · simp only [hc, beq_self_eq_true, decide_eq_true hkl, Bool.and_self, ↓reduceIte,
          hlt k x hk, and_self, hnext k x hk]
      · have : ((k % 2 == 0) == black) = false := by simpa using hc
        simp only [this, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hc, and_false, hgx]
    | none =>
      have hkl := List.getElem?_eq_none_iff.mp hk
      have hgx : (chgFrom f w 0).getD k w = w := by rw [List.getD_eq_getElem?_getD, hk]; rfl
      have : (decide (k < (chgFrom f w 0).length) && (k % 2 == 0) == black) = false := by
        simp; omega
      simp only [this, Bool.false_eq_true, ↓reduceIte, hgx, Nat.lt_irrefl, false_and]
  refine ⟨hB1, ?_⟩
  simp only [b2, hb1]
  rw [← hB1]
  generalize (if k < (chgFrom f w 0).length && (k % 2 == 0) == black then k + 1 else k) = k1
  cases hk : (chgFrom f w 0)[k1]? with
  | some x =>
    obtain ⟨hkl, -⟩ := List.getElem?_eq_some_iff.mp hk
    have hgx : (chgFrom f w 0).getD k1 w = x := by rw [List.getD_eq_getElem?_getD, hk]; rfl
    rw [hgx, hnext k1 x hk]
    simp [hkl]
  | none =>
    have hkl := List.getElem?_eq_none_iff.mp hk
    have hgx : (chgFrom f w 0).getD k1 w = w := by rw [List.getD_eq_getElem?_getD, hk]; rfl
    rw [hgx]
    simp [nextChange]; omega

/-! ### The changing elements of a packed row -/

/-- No changing elements in a run of pixels equal to the one before it. -/
private theorem chgFrom_skip (f : Nat → Bool) (w : Nat) : ∀ m x, x + m ≤ w →
    (∀ k, k < m → f (x + k) = prevPx f x) → chgFrom f w x = chgFrom f w (x + m) := by
  intro m
  induction m with
  | zero => intro x _ _; rfl
  | succ m ih =>
    intro x hm hk
    have h0 := hk 0 (by omega)
    simp only [Nat.add_zero] at h0
    rw [chgFrom_lt f (by omega), show isChg f x = false by simp [isChg, h0], ite_eq_right (by simp),
      ih (x + 1) (by omega) (fun k hk' => by
        rw [prevPx_succ, h0, ← hk (k + 1) (by omega)]; congr 1; omega)]
    congr 1; omega

/-- **`changesFrom` lists the changing elements** of row `y` from column `x`, given the
colour `col` of the pixel before `x`. -/
private theorem changesFrom_eq (bm : JBIG2.Bitmap) (y : Nat) : ∀ fuel x (col : Bool) (acc : Array Nat),
    x ≤ bm.width → col = prevPx (fun z => bm.get z y) x → bm.width - x < fuel →
    (JBIG2.Mmr.changesFrom bm y fuel x col acc).toList =
      acc.toList ++ chgFrom (fun z => bm.get z y) bm.width x := by
  intro fuel
  induction fuel with
  | zero => intro x col acc _ _ h; omega
  | succ fuel ih =>
    intro x col acc hx hcol hf
    simp only [JBIG2.Mmr.changesFrom]
    by_cases hw : bm.width ≤ x
    · rw [ite_eq_left hw, chgFrom_ge _ hw]; simp
    · rw [ite_eq_right hw]
      by_cases hs : (x % 8 == 0 && decide (x + 8 ≤ bm.width) &&
          bm.rowByte y (x / 8) == (if col then (0xFF : UInt8) else 0)) = true
      · rw [ite_eq_left hs]
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hs
        obtain ⟨⟨h8, hx8⟩, hb⟩ := hs
        have hpx : ∀ k, k < 8 → bm.get (x + k) y = col := by
          intro k hk
          have := JBIG2.Bitmap.bitAt_rowByte bm y (x / 8) hk (by omega)
          rw [show 8 * (x / 8) + k = x + k by omega] at this
          rw [← this, hb]
          cases col
          · exact JBIG2.Bitmap.bitAt_zero k
          · exact JBIG2.Bitmap.bitAt_ff hk
        have hcol8 : col = prevPx (fun z => bm.get z y) (x + 8) := by
          rw [show x + 8 = (x + 7) + 1 by omega, prevPx_succ]; exact (hpx 7 (by omega)).symm
        rw [ih (x + 8) col acc hx8 hcol8 (by omega),
          chgFrom_skip _ _ 8 x hx8 (fun k hk => by rw [hpx k hk, hcol])]
      · rw [ite_eq_right hs]
        have hp : JBIG2.Bitmap.bitAt (bm.rowByte y (x / 8)) (x % 8) = bm.get x y := by
          have := JBIG2.Bitmap.bitAt_rowByte bm y (x / 8) (k := x % 8) (by omega) (by omega)
          rwa [show 8 * (x / 8) + x % 8 = x by omega] at this
        simp only [hp]
        rw [chgFrom_lt _ (by omega)]
        by_cases hne : (bm.get x y != col) = true
        · rw [ite_eq_left hne]
          have hc : isChg (fun z => bm.get z y) x = true := by
            simp only [isChg]; rw [← hcol]; exact hne
          rw [ih (x + 1) _ _ (by omega) (by rw [prevPx_succ]) (by omega), ite_eq_left hc,
            Array.toList_push]
          simp
        · rw [ite_eq_right hne]
          have hpc : bm.get x y = col := by simpa using hne
          have hc : isChg (fun z => bm.get z y) x = false := by
            simp only [isChg]; rw [← hcol, hpc]; simp
          rw [ih (x + 1) _ _ (by omega) (by rw [prevPx_succ]; exact hpc.symm) (by omega),
            ite_eq_right (by simp [hc])]

/-- **The changing elements of row `y`** of a bitmap are the spec's. -/
theorem changesOf_eq (bm : JBIG2.Bitmap) (y : Nat) :
    (JBIG2.Mmr.changesOf bm y).toList = chgFrom (fun z => bm.get z y) bm.width 0 := by
  rw [JBIG2.Mmr.changesOf_eq_changesFrom]
  rw [changesFrom_eq bm y _ 0 false #[] (Nat.zero_le _) rfl (by omega)]
  rfl


/-! ## Painting packed rows -/

/-- Closes a Boolean equation between combinations of `decide`d linear facts. -/
local macro "bool_omega" : tactic =>
  `(tactic| (rw [Bool.eq_iff_iff]
             simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.true_or,
               Bool.false_or, Bool.or_true, Bool.or_false, true_iff, iff_true, Bool.false_eq_true,
               false_iff, iff_false, true_or, false_or, or_false, or_true, Bool.true_and,
               Bool.and_true, Bool.false_and, Bool.and_false, and_true, true_and, not_and]
             all_goals omega))

/-- `orByte` keeps the width. -/
@[simp] private theorem width_orByte (bm : JBIG2.Bitmap) (y c : Nat) (m : UInt8) :
    (JBIG2.Mmr.orByte bm y c m).width = bm.width := by simp [JBIG2.Mmr.orByte]

/-- `orByte` keeps the height. -/
@[simp] private theorem height_orByte (bm : JBIG2.Bitmap) (y c : Nat) (m : UInt8) :
    (JBIG2.Mmr.orByte bm y c m).height = bm.height := by simp [JBIG2.Mmr.orByte]

/-- Pixels after `orByte`. -/
private theorem get_orByte (bm : JBIG2.Bitmap) (y c : Nat) (m : UInt8) (x y' : Nat) :
    (JBIG2.Mmr.orByte bm y c m).get x y' =
      (bm.get x y' || (decide (y' = y ∧ x / 8 = c ∧ x < bm.width ∧ y < bm.height) &&
        JBIG2.Bitmap.bitAt m (x % 8))) := by
  have hor : JBIG2.Mmr.orByte bm y c m = bm.setByte y c (bm.rowByte y c ||| m) := by
    unfold JBIG2.Mmr.orByte JBIG2.Bitmap.setByte JBIG2.Bitmap.rowByte
    by_cases h : y < bm.height ∧ c < bm.stride
    · rw [dite_eq_left h, dite_eq_left h]
      simp only [dite_eq_left (show y < bm.height ∧ c < (bm.width + 7) / 8 from h)]
      rfl
    · rw [dite_eq_right h]
      simp only [dite_eq_right (show ¬(y < bm.height ∧ c < (bm.width + 7) / 8) from h)]
  rw [hor, JBIG2.Bitmap.get_setByte]
  by_cases h : y' = y ∧ x / 8 = c ∧ x < bm.width ∧ y < bm.height
  · rw [ite_eq_left h, decide_eq_true h, Bool.true_and, JBIG2.Bitmap.bitAt_or _ _ (by omega)]
    obtain ⟨rfl, rfl, hx, -⟩ := h
    rw [JBIG2.Bitmap.bitAt_rowByte _ _ _ (by omega) (by omega),
      show 8 * (x / 8) + x % 8 = x by omega]
  · rw [ite_eq_right h, decide_eq_false h]; simp

/-- `fillBytes` keeps the width and height. -/
private theorem size_fillBytes (y : Nat) : ∀ n (bm : JBIG2.Bitmap) c,
    (JBIG2.Mmr.fillBytes bm y c n).width = bm.width ∧
      (JBIG2.Mmr.fillBytes bm y c n).height = bm.height := by
  intro n
  induction n with
  | zero => intro bm c; exact ⟨rfl, rfl⟩
  | succ n ih =>
    intro bm c
    simp only [JBIG2.Mmr.fillBytes]
    rw [(ih _ _).1, (ih _ _).2]; simp

/-- Pixels after `fillBytes`. -/
private theorem get_fillBytes (y : Nat) : ∀ n (bm : JBIG2.Bitmap) c x y',
    (JBIG2.Mmr.fillBytes bm y c n).get x y' =
      (bm.get x y' || decide (y' = y ∧ c ≤ x / 8 ∧ x / 8 < c + n ∧ x < bm.width ∧ y < bm.height)) := by
  intro n
  induction n with
  | zero => intro bm c x y'; simp only [JBIG2.Mmr.fillBytes]; cases bm.get x y' <;> bool_omega
  | succ n ih =>
    intro bm c x y'
    simp only [JBIG2.Mmr.fillBytes]
    rw [ih, JBIG2.Bitmap.get_setByte]
    simp only [JBIG2.Bitmap.width_setByte, JBIG2.Bitmap.height_setByte]
    by_cases h : y' = y ∧ x / 8 = c ∧ x < bm.width ∧ y < bm.height
    · rw [ite_eq_left h, JBIG2.Bitmap.bitAt_ff (by omega)]; cases bm.get x y' <;> bool_omega
    · rw [ite_eq_right h]
      cases bm.get x y' <;> bool_omega

/-- The head mask of `paint`. -/
private theorem bitAt_m0 (a k : Nat) (ha : a < 8) (hk : k < 8) :
    JBIG2.Bitmap.bitAt ((0xFF : UInt8) >>> a.toUInt8) k = decide (a ≤ k) := by
  have key : ∀ a k : Fin 8,
      JBIG2.Bitmap.bitAt ((0xFF : UInt8) >>> a.val.toUInt8) k.val = decide (a.val ≤ k.val) := by
    decide +kernel
  exact key ⟨a, ha⟩ ⟨k, hk⟩

/-- The tail mask of `paint`. -/
private theorem bitAt_m1 (a k : Nat) (ha : a < 8) (hk : k < 8) :
    JBIG2.Bitmap.bitAt (((0xFF00 : UInt16) >>> (a + 1).toUInt16).toUInt8) k = decide (k ≤ a) := by
  have key : ∀ a k : Fin 8,
      JBIG2.Bitmap.bitAt (((0xFF00 : UInt16) >>> (a.val + 1).toUInt16).toUInt8) k.val =
        decide (k.val ≤ a.val) := by
    decide +kernel
  exact key ⟨a, ha⟩ ⟨k, hk⟩

/-- `paint` keeps the width and height. -/
private theorem size_paint (bm : JBIG2.Bitmap) (y x0 x1 : Nat) :
    (JBIG2.Mmr.paint bm y x0 x1).width = bm.width ∧
      (JBIG2.Mmr.paint bm y x0 x1).height = bm.height := by
  unfold JBIG2.Mmr.paint
  simp only
  split
  · exact ⟨rfl, rfl⟩
  · split
    · simp
    · simp [(size_fillBytes _ _ _ _).1, (size_fillBytes _ _ _ _).2]

/-- **Pixels after `paint`**: the pixels `[x0, x1)` of row `y` inside the bitmap are set,
every other pixel is unchanged. -/
theorem get_paint (bm : JBIG2.Bitmap) (y x0 x1 x y' : Nat) :
    (JBIG2.Mmr.paint bm y x0 x1).get x y' =
      (bm.get x y' || decide (y' = y ∧ x0 ≤ x ∧ x < x1 ∧ x < bm.width ∧ y < bm.height)) := by
  unfold JBIG2.Mmr.paint
  simp only
  split
  · rename_i h
    cases bm.get x y' <;> bool_omega
  · rename_i h
    split
    · rename_i hc
      simp only [beq_iff_eq] at hc
      rw [get_orByte]
      by_cases hin : y' = y ∧ x / 8 = x0 / 8 ∧ x < bm.width ∧ y < bm.height
      · rw [decide_eq_true hin, Bool.true_and, JBIG2.Bitmap.bitAt_and _ _ (by omega),
          bitAt_m0 _ _ (by omega) (by omega), bitAt_m1 _ _ (by omega) (by omega)]
        cases bm.get x y' <;> bool_omega
      · rw [decide_eq_false hin]
        cases bm.get x y' <;> bool_omega
    · rename_i hc
      simp only [beq_iff_eq] at hc
      rw [get_orByte, get_fillBytes, get_orByte]
      simp only [width_orByte, height_orByte, (size_fillBytes _ _ _ _).1,
        (size_fillBytes _ _ _ _).2]
      have e0 := bitAt_m0 (x0 % 8) (x % 8) (by omega) (by omega)
      have e1 := bitAt_m1 ((min x1 bm.width - 1) % 8) (x % 8) (by omega) (by omega)
      rw [e0, e1]
      cases bm.get x y' <;> bool_omega

/-- The row `y` of a bitmap as the spec's `List Bool`. -/
def rowOf (bm : JBIG2.Bitmap) (y : Nat) : List Bool := rowList (fun x => bm.get x y) bm.width

/-- **`paint` is the spec's `paint`** on row `y`. -/
theorem rowOf_paint (bm : JBIG2.Bitmap) {y : Nat} (hy : y < bm.height) (x0 x1 : Nat) :
    rowOf (JBIG2.Mmr.paint bm y x0 x1) y = paint (rowOf bm y) x0 x1 := by
  apply List.ext_getElem
  · simp [rowOf, length_rowList, length_paint, (size_paint _ _ _ _).1]
  · intro i h1 h2
    simp only [rowOf, rowList, paint, List.getElem_mapIdx, List.getElem_map, List.getElem_range,
      get_paint, (size_paint _ _ _ _).1]
    simp only [rowOf, rowList, List.length_map, List.length_range, (size_paint _ _ _ _).1] at h1
    cases bm.get i y <;> simp [hy, h1]

/-- Painting row `y` leaves the other rows. -/
private theorem get_paint_ne (bm : JBIG2.Bitmap) {y y' : Nat} (h : y' ≠ y) (x0 x1 x : Nat) :
    (JBIG2.Mmr.paint bm y x0 x1).get x y' = bm.get x y' := by
  rw [get_paint]; simp [h]


/-! ## The fast row decoders over an abstract mode table

Lean cannot generate the equation lemmas of `JBIG2.Mmr.decodeRow` and `JBIG2.Mmr.decodeRows`:
their definitional checks reduce `readCode modeTable`, which evaluates the 4096-entry mode
table. `decodeRowT`/`decodeRowsT` are the same functions with the table as a parameter; the
bridges (`decodeRow_eq`, `decodeRows_eq`) unfold the originals (`delta`), abstract the table
(`generalize`) and compare by `rfl`, so nothing is evaluated. -/

/-- `JBIG2.Mmr.decodeRow` with the mode table `T` as a parameter: the same body, written
with `JBIG2.Mmr.decodeRow`'s own auxiliary matchers so that the bridge compares arguments
only. -/
def decodeRowT (T : JBIG2.Mmr.CodeTable Mode) (w y : Nat) (C : Array Nat) :
    (fuel : Nat) → JBIG2.Bitmap → BitReader → (a0 : Nat) → (start black : Bool) → (hint : Nat) →
      Except Error (JBIG2.Bitmap × BitReader)
  | 0, _, b, _, _, _, _ => .error (Error.malformed .mmr (b.bpos / 8) (a := 5))
  | fuel + 1, bm, b, a0, start, black, hint =>
    if (!start && decide (w ≤ a0)) = true then Except.ok (bm, b)
    else
      JBIG2.Mmr.decodeRow.match_5 (fun _ => Except Error (JBIG2.Bitmap × BitReader))
        (JBIG2.Mmr.readCode T 1 b) (fun e => Except.error e)
        fun m b' =>
        JBIG2.Mmr.decodeRow.match_3 (fun _ => Except Error (JBIG2.Bitmap × BitReader)) m
          (fun _ =>
            JBIG2.Mmr.decodeRow.match_1 (fun _ => Except Error (JBIG2.Bitmap × BitReader))
              (JBIG2.Mmr.refB1B2 C w a0 start black hint) fun _ p k =>
              if (!start && black) = true then
                decodeRowT T w y C fuel (JBIG2.Mmr.paint bm y a0 p) b' (max p a0) false true k
              else decodeRowT T w y C fuel bm b' p false black k)
          (fun d =>
            JBIG2.Mmr.decodeRow.match_1 (fun _ => Except Error (JBIG2.Bitmap × BitReader))
              (JBIG2.Mmr.refB1B2 C w a0 start black hint) fun q _ k =>
              let a1 := Spec.Mmr.vTarget w q d
              if (!start && black) = true then
                decodeRowT T w y C fuel (JBIG2.Mmr.paint bm y a0 a1) b' (max a1 a0) false false k
              else decodeRowT T w y C fuel bm b' a1 false (!black) k)
          (fun _ =>
            JBIG2.Mmr.readRun.match_1 (fun _ => Except Error (JBIG2.Bitmap × BitReader))
              (JBIG2.Mmr.readRun black (b'.bitsLeft + 1) b' 0)
              (fun e => Except.error e) fun r1 b1 =>
              JBIG2.Mmr.readRun.match_1 (fun _ => Except Error (JBIG2.Bitmap × BitReader))
                (JBIG2.Mmr.readRun (!black) (b1.bitsLeft + 1) b1 0)
                (fun e => Except.error e) fun r2 b2 =>
                let x0 := if start = true then 0 else a0
                let x1 := min (x0 + r1) w
                let x2 := min (x1 + r2) w
                let bm := if black = true then JBIG2.Mmr.paint bm y x0 x1 else JBIG2.Mmr.paint bm y x1 x2
                decodeRowT T w y C fuel bm b2 x2 false black hint)
          (fun _ => Except.error (Error.malformed .mmr (b.bpos / 8) (a := 3)))
          (fun _ => Except.error (Error.malformed .mmr (b.bpos / 8) (a := 4)))

/-- The type of a row decoder (`JBIG2.Mmr.decodeRow`'s). -/
abbrev RowDec : Type :=
  Nat → Nat → Array Nat → Nat → JBIG2.Bitmap → BitReader → Nat → Bool → Bool → Nat →
    Except Error (JBIG2.Bitmap × BitReader)

/-- `JBIG2.Mmr.decodeRows` with the row decoder `R` as a parameter: its compiled body
(`Nat.brecOn` and its own matchers) with `R` for `JBIG2.Mmr.decodeRow`. -/
noncomputable def decodeRowsF (R : RowDec) (w n y : Nat) (bm : JBIG2.Bitmap) (C : Array Nat) (b : BitReader) :
    Except Error (JBIG2.Bitmap × BitReader) :=
  Nat.brecOn (motive := fun _ =>
      Nat → JBIG2.Bitmap → Array Nat → BitReader → Except Error (JBIG2.Bitmap × BitReader)) n
    (fun x f x_1 x_2 x_3 x_4 =>
      JBIG2.Mmr.decodeRows.match_5
        (fun (x _ : Nat) (_ : JBIG2.Bitmap) (_ : Array Nat) (_ : BitReader) =>
          Nat.below (motive := fun _ =>
              Nat → JBIG2.Bitmap → Array Nat → BitReader → Except Error (JBIG2.Bitmap × BitReader)) x →
            Except Error (JBIG2.Bitmap × BitReader))
        x x_1 x_2 x_3 x_4
        (fun _ bm _ b _ => Except.ok (bm, b))
        (fun n y bm C b x =>
          JBIG2.Mmr.decodeRows.match_3 (fun _ => Except Error (JBIG2.Bitmap × BitReader))
            (R w y C (b.bitsLeft + 1) bm b 0 true false 0) (fun e => Except.error e)
            fun bm b =>
            JBIG2.Mmr.decodeRows.match_1
              (fun (n : Nat) =>
                Nat.below (motive := fun _ =>
                    Nat → JBIG2.Bitmap → Array Nat → BitReader → Except Error (JBIG2.Bitmap × BitReader))
                    (Nat.succ n) →
                  Except Error (JBIG2.Bitmap × BitReader))
              n (fun _ _ => Except.ok (bm, b))
              (fun _ x => x.1 (y + 1) bm (JBIG2.Mmr.changesOf bm y) b) x)
        f)
    y bm C b

/-- `decodeRowsF` with no rows. -/
private theorem decodeRowsF_zero (R : RowDec) (w y : Nat) (bm : JBIG2.Bitmap) (C : Array Nat)
    (b : BitReader) : decodeRowsF R w 0 y bm C b = .ok (bm, b) := rfl

/-- One step of `decodeRowsF`. -/
private theorem decodeRowsF_succ (R : RowDec) (w n y : Nat) (bm : JBIG2.Bitmap) (C : Array Nat)
    (b : BitReader) :
    decodeRowsF R w (n + 1) y bm C b =
      match R w y C (b.bitsLeft + 1) bm b 0 true false 0 with
      | .error e => .error e
      | .ok (bm, b) =>
        match n with
        | 0 => .ok (bm, b)
        | n + 1 => decodeRowsF R w (n + 1) (y + 1) bm (JBIG2.Mmr.changesOf bm y) b := by
  cases n <;> rfl

/-- **Bridge**: `JBIG2.Mmr.decodeRow` is `decodeRowT` on the mode table. -/
theorem decodeRow_eq (w y : Nat) (C : Array Nat) (fuel : Nat) (bm : JBIG2.Bitmap) (b : BitReader)
    (a0 : Nat) (start black : Bool) (hint : Nat) :
    JBIG2.Mmr.decodeRow w y C fuel bm b a0 start black hint =
      decodeRowT JBIG2.Mmr.modeTable w y C fuel bm b a0 start black hint := by
  delta JBIG2.Mmr.decodeRow JBIG2.Mmr.decodeRow._f decodeRowT decodeRowT._f
  generalize JBIG2.Mmr.modeTable = T
  revert T
  exact id (fun _ => rfl)

/-- **Bridge**: `JBIG2.Mmr.decodeRows` is `decodeRowsF` on `JBIG2.Mmr.decodeRow`. -/
private theorem decodeRows_eqF (w n y : Nat) (bm : JBIG2.Bitmap) (C : Array Nat) (b : BitReader) :
    JBIG2.Mmr.decodeRows w n y bm C b = decodeRowsF JBIG2.Mmr.decodeRow w n y bm C b := by
  delta JBIG2.Mmr.decodeRows JBIG2.Mmr.decodeRows._f decodeRowsF
  generalize (JBIG2.Mmr.decodeRow : RowDec) = R
  revert R
  exact id (fun _ => rfl)

/-- **Bridge**: `JBIG2.Mmr.decodeRows` is `decodeRowsF` on `decodeRowT` of the mode table. -/
theorem decodeRows_eq (w n y : Nat) (bm : JBIG2.Bitmap) (C : Array Nat) (b : BitReader) :
    JBIG2.Mmr.decodeRows w n y bm C b =
      decodeRowsF (decodeRowT JBIG2.Mmr.modeTable) w n y bm C b := by
  rw [decodeRows_eqF]
  have : (JBIG2.Mmr.decodeRow : RowDec) = decodeRowT JBIG2.Mmr.modeTable := by
    funext w y C fuel bm b a0 start black hint
    exact decodeRow_eq w y C fuel bm b a0 start black hint
  rw [this]


/-! ## Rows -/

/-- `ERel` is monotone in the relation on successes. -/
theorem ERel.mono {α β : Type} {p : Nat} {R S : α → β → Prop} (hRS : ∀ a b, R a b → S a b) :
    ∀ {x : Except Error α} {y : Except Error β}, ERel p R x y → ERel p S x y := by
  intro x y h
  cases x <;> cases y <;> simp only [ERel] at h ⊢
  · exact h
  · exact hRS _ _ h

/-- What a row decode keeps: the reader moves forward, the size stays, and every row but
`y` is untouched. -/
def RowOut (y : Nat) (bm : JBIG2.Bitmap) (b : BitReader) (x : JBIG2.Bitmap × BitReader)
    (z : List Bool × List Bool) : Prop :=
  rowOf x.1 y = z.1 ∧ x.2.remBits = z.2 ∧ Fwd b x.2 ∧ x.1.width = bm.width ∧
    x.1.height = bm.height ∧ ∀ x' y', y' ≠ y → x.1.get x' y' = bm.get x' y'

/-- Chaining `RowOut` through one painting step and a forward move. -/
private theorem RowOut.chain {y : Nat} {bm bm' : JBIG2.Bitmap} {b b' : BitReader}
    (hw : bm'.width = bm.width) (hh : bm'.height = bm.height)
    (hg : ∀ x' y', y' ≠ y → bm'.get x' y' = bm.get x' y') (hf : Fwd b b') :
    ∀ x z, RowOut y bm' b' x z → RowOut y bm b x z := by
  intro x z ⟨h1, h2, h3, h4, h5, h6⟩
  exact ⟨h1, h2, hf.trans h3, h4.trans hw, h5.trans hh, fun x' y' hy => (h6 x' y' hy).trans (hg x' y' hy)⟩

/-- **`decodeRow` is the spec's `decodeRow`** (same fuel): on row `y` of the bitmap against
the reference row with pixels `f` (changing elements `C`), from a state that abstracts to the
spec's (`start` ↔ `a0 = none`). -/
theorem decodeRow_rel (T : JBIG2.Mmr.CodeTable Mode) (hT : Good T) (hTc : T.codes = modeCodes)
    (w y : Nat) (C : Array Nat) (f : Nat → Bool)
    (hC : C.toList = chgFrom f w 0) {p total : Nat} :
    ∀ (fuel : Nat) (bm : JBIG2.Bitmap) (b : BitReader) (a0 : Nat) (start black : Bool)
      (hint : Nat) (st : RowState),
      bm.width = w → y < bm.height → Base p total b →
      st.row = rowOf bm y → st.a0 = (if start then none else some a0) → black = st.black →
      ERel p (RowOut y bm b)
        (decodeRowT T w y C fuel bm b a0 start black hint)
        (decodeRow w total (rowList f w) fuel st b.remBits) := by
  intro fuel
  induction fuel with
  | zero =>
    intro bm b a0 start black hint st _ _ hb _ _ _
    simp only [decodeRowT, decodeRow, ERel, shiftE_malformed hb]
  | succ fuel ih =>
    intro bm b a0 start black hint st hw hy hb hrow ha0 hbl
    obtain ⟨row, sa0, sbl⟩ := st
    simp only at hrow ha0 hbl
    subst hrow ha0 hbl
    simp only [decodeRowT, decodeRow]
    by_cases hd : (!start && decide (w ≤ a0)) = true
    · have hd' : rowDone w (if start then none else some a0) = true := by
        cases start <;> simp_all [rowDone]
      rw [ite_eq_left hd, ite_eq_left hd']
      exact ⟨rfl, rfl, Fwd.refl b, rfl, rfl, fun _ _ _ => rfl⟩
    · have hd' : rowDone w (if start then none else some a0) = false := by
        cases start <;> simp_all [rowDone]
      have ha : start = false → a0 < w := by
        intro hs; subst hs; simp at hd; omega
      rw [ite_eq_right hd, hd']
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hrc : ERel p (fun (x : Mode × BitReader) (z : Mode × List Bool) =>
          x.1 = z.1 ∧ x.2.remBits = z.2 ∧ Fwd b x.2)
          (JBIG2.Mmr.readCode T 1 b) (readCode modeCodes 1 total b.remBits) := by
        rw [← hTc]; exact readCode_rel hT 1 hb
      revert hrc
      cases JBIG2.Mmr.readCode T 1 b with
      | error e =>
        cases readCode modeCodes 1 total b.remBits with
        | error e' => intro h; exact h
        | ok z => intro h; exact h.elim
      | ok x =>
        cases readCode modeCodes 1 total b.remBits with
        | error e' => intro h; exact h.elim
        | ok z =>
          intro hrc
          obtain ⟨m, b'⟩ := x
          obtain ⟨m', rest⟩ := z
          obtain ⟨h1, h2, h3⟩ := hrc
          simp only at h1 h2 h3
          subst h1 h2
          have hb' := hb.fwd h3
          have hR := refB1B2_spec f w C hC a0 start black ha hint
          generalize JBIG2.Mmr.refB1B2 C w a0 start black hint = R at hR
          obtain ⟨B1, B2, K⟩ := R
          simp only at hR
          obtain ⟨hB1, hB2⟩ := hR
          cases m with
          | pass =>
            simp only [passStep, ← hB2]
            cases start <;> cases black
            · simp only [Bool.not_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
              exact ERel.mono (RowOut.chain rfl rfl (fun _ _ _ => rfl) h3)
                (ih bm b' B2 false false K _ hw hy hb' rfl rfl rfl)
            · simp only [Bool.not_false, Bool.and_true, ↓reduceIte, Bool.false_eq_true]
              rw [← rowOf_paint bm hy]
              have hs := size_paint bm y a0 B2
              exact ERel.mono (RowOut.chain hs.1 hs.2 (fun x' y' h => get_paint_ne bm h _ _ _) h3)
                (ih _ b' (max B2 a0) false true K _ (hs.1.trans hw) (hs.2 ▸ hy) hb' rfl rfl rfl)
            · simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
              exact ERel.mono (RowOut.chain rfl rfl (fun _ _ _ => rfl) h3)
                (ih bm b' B2 false false K _ hw hy hb' rfl rfl rfl)
            · simp only [Bool.not_true, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
              exact ERel.mono (RowOut.chain rfl rfl (fun _ _ _ => rfl) h3)
                (ih bm b' B2 false true K _ hw hy hb' rfl rfl rfl)
          | vertical d =>
            simp only [verticalStep, ← hB1]
            cases start <;> cases black
            · simp only [Bool.not_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
              exact ERel.mono (RowOut.chain rfl rfl (fun _ _ _ => rfl) h3)
                (ih bm b' _ false true K _ hw hy hb' rfl rfl rfl)
            · simp only [Bool.not_false, Bool.and_true, ↓reduceIte, Bool.false_eq_true]
              rw [← rowOf_paint bm hy]
              have hs := size_paint bm y a0 (vTarget w B1 d)
              exact ERel.mono (RowOut.chain hs.1 hs.2 (fun x' y' h => get_paint_ne bm h _ _ _) h3)
                (ih _ b' _ false false K _ (hs.1.trans hw) (hs.2 ▸ hy) hb' rfl rfl rfl)
            · simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
              exact ERel.mono (RowOut.chain rfl rfl (fun _ _ _ => rfl) h3)
                (ih bm b' _ false true K _ hw hy hb' rfl rfl rfl)
            · simp only [Bool.not_true, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
              exact ERel.mono (RowOut.chain rfl rfl (fun _ _ _ => rfl) h3)
                (ih bm b' _ false false K _ hw hy hb' rfl rfl rfl)
          | horizontal =>
            simp only
            have hl : b'.bitsLeft = b'.remBits.length := (BitReader.length_remBits b').symm
            rw [hl]
            have hr1 := readRun_rel black (b'.remBits.length + 1) b' 0 hb'
            revert hr1
            cases JBIG2.Mmr.readRun black (b'.remBits.length + 1) b' 0 with
            | error e =>
              cases readRun black total (b'.remBits.length + 1) b'.remBits with
              | error e' => intro h; exact h
              | ok z => intro h; exact h.elim
            | ok x =>
              cases readRun black total (b'.remBits.length + 1) b'.remBits with
              | error e' => intro h; exact h.elim
              | ok z =>
                intro hr1
                obtain ⟨r1, c1⟩ := x
                obtain ⟨r1', rest1⟩ := z
                obtain ⟨g1, g2, g3⟩ := hr1
                simp only [Nat.zero_add] at g1 g2 g3
                subst g1 g2
                have hc1 := hb'.fwd g3
                simp only
                rw [(BitReader.length_remBits c1).symm]
                have hr2 := readRun_rel (!black) (c1.remBits.length + 1) c1 0 hc1
                revert hr2
                cases JBIG2.Mmr.readRun (!black) (c1.remBits.length + 1) c1 0 with
                | error e =>
                  cases readRun (!black) total (c1.remBits.length + 1) c1.remBits with
                  | error e' => intro h; exact h
                  | ok z => intro h; exact h.elim
                | ok x =>
                  cases readRun (!black) total (c1.remBits.length + 1) c1.remBits with
                  | error e' => intro h; exact h.elim
                  | ok z =>
                    intro hr2
                    obtain ⟨r2, c2⟩ := x
                    obtain ⟨r2', rest2⟩ := z
                    obtain ⟨k1, k2, k3⟩ := hr2
                    simp only [Nat.zero_add] at k1 k2 k3
                    subst k1 k2
                    have hc2 := hc1.fwd k3
                    simp only [horizontalStep]
                    have hx0 : (if start then none else some a0).getD 0 = (if start then 0 else a0) := by
                      cases start <;> rfl
                    rw [hx0]
                    generalize (if start then 0 else a0) = x0
                    have hf3 := h3.trans (g3.trans k3)
                    cases black
                    · simp only [Bool.false_eq_true, ↓reduceIte]
                      rw [← rowOf_paint bm hy]
                      have hs := size_paint bm y (min (x0 + r1) w) (min (min (x0 + r1) w + r2) w)
                      exact ERel.mono (RowOut.chain hs.1 hs.2
                        (fun x' y' h => get_paint_ne bm h _ _ _) hf3)
                        (ih _ c2 _ false false hint _ (hs.1.trans hw) (hs.2 ▸ hy) hc2 rfl rfl rfl)
                    · simp only [↓reduceIte]
                      rw [← rowOf_paint bm hy]
                      have hs := size_paint bm y x0 (min (x0 + r1) w)
                      exact ERel.mono (RowOut.chain hs.1 hs.2
                        (fun x' y' h => get_paint_ne bm h _ _ _) hf3)
                        (ih _ c2 _ false true hint _ (hs.1.trans hw) (hs.2 ▸ hy) hc2 rfl rfl rfl)
          | extension n =>
            simp only [ERel, shiftE_malformed hb]
          | eol =>
            simp only [ERel, shiftE_malformed hb]


/-! ## The rows and the region -/

/-- What the rows' decode keeps and produces: the spec's rows are the bitmap's rows `y …
y + n − 1`, the reader moves forward, the size stays, and the rows before `y` are
untouched. -/
def RowsOut (y n : Nat) (bm : JBIG2.Bitmap) (b : BitReader) (x : JBIG2.Bitmap × BitReader)
    (z : List (List Bool) × List Bool) : Prop :=
  z.1 = (List.range n).map (fun j => rowOf x.1 (y + j)) ∧ x.2.remBits = z.2 ∧ Fwd b x.2 ∧
    x.1.width = bm.width ∧ x.1.height = bm.height ∧ ∀ x' y', y' < y → x.1.get x' y' = bm.get x' y'

/-- A white row is the spec's all-white row. -/
private theorem rowOf_white (bm : JBIG2.Bitmap) (y : Nat) (h : ∀ x, bm.get x y = false) :
    rowOf bm y = List.replicate bm.width false := by
  apply List.ext_getElem
  · simp [rowOf, length_rowList]
  · intro i h1 h2; simp [rowOf, rowList, h]

/-- An all-white row has no changing elements. -/
private theorem chgFrom_white (w : Nat) : chgFrom (fun _ => false) w 0 = [] := by
  unfold chgFrom
  rw [List.filter_eq_nil_iff]
  intro x _
  simp [isChg, prevPx]

/-- **The rows**: `decodeRowsF (decodeRowT T)` (the fast `decodeRows`) is the spec's
`decodeRows` on the remaining bits, from row `y` of a bitmap whose rows from `y` on are white,
against the reference row with pixels `f` (changing elements `C`). -/
theorem decodeRows_rel (T : JBIG2.Mmr.CodeTable Mode) (hT : Good T) (hTc : T.codes = modeCodes)
    (w : Nat) {p total : Nat} :
    ∀ (n y : Nat) (bm : JBIG2.Bitmap) (C : Array Nat) (f : Nat → Bool) (b : BitReader),
      bm.width = w → y + n ≤ bm.height → Base p total b → C.toList = chgFrom f w 0 →
      (∀ x y', y ≤ y' → bm.get x y' = false) →
      ERel p (RowsOut y n bm b) (decodeRowsF (decodeRowT T) w n y bm C b)
        (decodeRows w total n (rowList f w) b.remBits) := by
  intro n
  induction n with
  | zero =>
    intro y bm C f b _ _ _ _ _
    rw [decodeRowsF_zero]
    exact ⟨rfl, rfl, Fwd.refl b, rfl, rfl, fun _ _ _ => rfl⟩
  | succ n ih =>
    intro y bm C f b hw hh hb hC hwh
    rw [decodeRowsF_succ]
    simp only [decodeRows]
    have hst : (RowState.start w).row = rowOf bm y := by
      rw [rowOf_white bm y (fun x => hwh x y (Nat.le_refl _)), hw]; rfl
    have hr := decodeRow_rel T hT hTc w y C f hC (b.bitsLeft + 1) bm b 0 true false 0
      (RowState.start w) hw (by omega) hb hst rfl rfl
    rw [← BitReader.length_remBits] at hr ⊢
    revert hr
    cases decodeRowT T w y C (b.remBits.length + 1) bm b 0 true false 0 with
    | error e =>
      cases decodeRow w total (rowList f w) (b.remBits.length + 1) (RowState.start w) b.remBits with
      | error e' => intro h; exact h
      | ok z => intro h; exact h.elim
    | ok x =>
      cases decodeRow w total (rowList f w) (b.remBits.length + 1) (RowState.start w) b.remBits with
      | error e' => intro h; exact h.elim
      | ok z =>
        intro hr
        obtain ⟨bm', b'⟩ := x
        obtain ⟨row, rest⟩ := z
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hr
        simp only at h1 h2 h3 h4 h5 h6
        subst h2
        dsimp only
        cases n with
        | zero =>
          simp only [decodeRows]
          refine ⟨?_, rfl, h3, h4, h5, fun x' y' hy => h6 x' y' (by omega)⟩
          simp [h1]
        | succ n =>
          dsimp only
          have hb' := hb.fwd h3
          have ih' := ih (y + 1) bm' (JBIG2.Mmr.changesOf bm' y) (fun z => bm'.get z y) b'
            (h4.trans hw) (by omega) hb' (by rw [changesOf_eq, h4, hw])
            (fun x y' hy' => by rw [h6 x y' (by omega)]; exact hwh x y' (by omega))
          have hrow : row = rowList (fun z => bm'.get z y) w := by rw [← h1, rowOf, h4, hw]
          rw [← hrow] at ih'
          revert ih'
          cases decodeRowsF (decodeRowT T) w (n + 1) (y + 1) bm' (JBIG2.Mmr.changesOf bm' y) b' with
          | error e =>
            cases decodeRows w total (n + 1) row b'.remBits with
            | error e' => intro h; exact h
            | ok z => intro h; exact h.elim
          | ok x =>
            cases decodeRows w total (n + 1) row b'.remBits with
            | error e' => intro h; exact h.elim
            | ok z =>
              intro hq
              obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hq
              refine ⟨?_, g2, h3.trans g3, g4.trans h4, g5.trans h5,
                fun x' y' hy => (g6 x' y' (by omega)).trans (h6 x' y' (by omega))⟩
              show row :: z.1 = List.map (fun j => rowOf x.1 (y + j)) (List.range (n + 1 + 1))
              have e0 : rowOf x.1 (y + 0) = row := by
                rw [Nat.add_zero, ← h1]
                unfold rowOf rowList
                rw [g4]
                congr 1
                funext x'
                exact g6 x' y (by omega)
              rw [g1]
              conv => rhs; rw [List.range_succ_eq_map, List.map_cons, List.map_map]
              rw [e0]
              congr 1
              apply List.map_congr_left
              intro j _
              simp only [Function.comp_apply]
              congr 1; omega

private theorem eofb_iff (b : BitReader) (hlen : 24 ≤ b.remBits.length) :
    eofbCode <+: b.remBits ↔ JBIG2.Mmr.peekPad b 24 = 0x001001 := by
  have hE : eofbCode.length = 24 := by decide
  have hEv : bitsToNat 0 eofbCode = 0x001001 := by decide
  have hpk : JBIG2.Mmr.peekPad b 24 = bitsToNat 0 (b.remBits.take 24) := by
    rw [peekPad_eq _ _ (by omega), BitReader.peekBitsPad_eq, List.take_append_of_le_length hlen]
  rw [hpk, List.prefix_iff_eq_take, hE]
  constructor
  · intro he; rw [← he, hEv]
  · intro hv
    exact JBIG2.Spec.HuffmanEquiv.bitsToNat_inj (by simp [hE]; omega) (by rw [hEv, hv])

/-- `skipEofb` is the spec's `skipEofb` on the remaining bits. -/
theorem skipEofb_rel (b : BitReader) :
    (JBIG2.Mmr.skipEofb b).remBits = skipEofb b.remBits ∧ Fwd b (JBIG2.Mmr.skipEofb b) := by
  have hl := BitReader.length_remBits b
  have hE : eofbCode.length = 24 := by decide
  unfold JBIG2.Mmr.skipEofb skipEofb
  by_cases h : b.bpos + 24 ≤ 8 * b.stop
  · rw [dite_eq_left h]
    have hlen : 24 ≤ b.remBits.length := by
      rw [hl]; simp only [BitReader.bitsLeft]; omega
    have hiff := eofb_iff b hlen
    by_cases hp : JBIG2.Mmr.peekPad b 24 = 0x001001
    · rw [ite_eq_left (by simp [hp]), ite_eq_left (hiff.mpr hp), hE]
      obtain ⟨h1, h2⟩ := advance_spec b 24 h
      exact ⟨h2, h1⟩
    · rw [ite_eq_right (by simp [hp]), ite_eq_right (fun h' => hp (hiff.mp h'))]
      exact ⟨rfl, Fwd.refl b⟩
  · rw [dite_eq_right h]
    have : ¬ eofbCode <+: b.remBits := by
      intro hp
      have := hp.length_le
      rw [hE, hl] at this; simp only [BitReader.bitsLeft] at this; omega
    rw [ite_eq_right this]
    exact ⟨rfl, Fwd.refl b⟩

/-- The byte reader at the next whole byte has the spec's aligned bits. -/
private theorem toReader_align {p total : Nat} {b : BitReader} (hb : Base p total b) (s s' : Stage) :
    (BitReader.ofReader (b.toReader s) s').remBits = align total b.remBits ∧
      (b.toReader s).data = b.data ∧ (b.toReader s).stop = b.stop := by
  refine ⟨?_, rfl, rfl⟩
  have hf : Fwd b (BitReader.ofReader (b.toReader s) s') := by
    refine ⟨rfl, rfl, ?_⟩
    simp only [BitReader.ofReader, BitReader.toReader]; omega
  rw [remBits_fwd hf]
  have hl := BitReader.length_remBits b
  have := b.bpos_le
  obtain ⟨h1, h2⟩ := hb
  simp only [align, hl, BitReader.bitsLeft, BitReader.ofReader, BitReader.toReader]
  congr 1
  omega

private theorem initialRows_rel (r : Reader) (w h : Nat) (b0 : BitReader)
    (hb0 : BitReader.ofReader r .mmr = b0) :
    ERel r.pos (fun (x : JBIG2.Bitmap × BitReader) (z : List (List Bool) × List Bool) =>
      x.1.toSpec = ⟨w, h, z.1⟩ ∧ x.2.remBits = z.2 ∧ Fwd b0 x.2 ∧
        Base r.pos b0.remBits.length x.2)
      (JBIG2.Mmr.decodeRows w h 0 (JBIG2.Bitmap.alloc w h false) #[] b0)
      (decodeRows w b0.remBits.length h (List.replicate w false) b0.remBits) := by
  have hTc : JBIG2.Mmr.modeTable.codes = modeCodes := rfl
  have hbase : Base r.pos b0.remBits.length b0 := by
    rw [BitReader.length_remBits, ← hb0]
    have := r.pos_le
    simp only [Base, BitReader.bitsLeft, BitReader.ofReader]; omega
  have hR := decodeRows_rel JBIG2.Mmr.modeTable good_modeTable hTc w h 0
    (JBIG2.Bitmap.alloc w h false) #[] (fun _ => false) b0 rfl (by simp) hbase
    (by rw [chgFrom_white])
    (fun x y' _ => by rw [JBIG2.Bitmap.get_alloc]; simp)
  have hrep : rowList (fun _ => false) w = List.replicate w false := by
    simp [rowList, List.map_const']
  rw [hrep] at hR
  rw [decodeRows_eq]
  refine ERel.mono ?_ hR
  rintro ⟨bm, b⟩ ⟨rows, rest⟩ ⟨g1, g2, g3, g4, g5, -⟩
  simp only at g1 g2 g3 g4 g5
  simp only [JBIG2.Bitmap.width_alloc, JBIG2.Bitmap.height_alloc] at g4 g5
  refine ⟨?_, g2, g3, hbase.fwd g3⟩
  simp only [JBIG2.Bitmap.toSpec, Spec.Bitmap.ofFn, g4, g5, g1, rowOf, rowList, Nat.zero_add]

/-- **C7, fast = spec** (headline): for every byte reader `r` and every size that passes
the `Limits` check, the fast MMR decoder and the specification on the remaining bits
(`(BitReader.ofReader r).remBits`) agree: both fail, with the fast error's offset the spec's
plus `r.pos`, or both succeed, the fast bitmap abstracting to the spec's (`toSpec`) and the
returned reader (same buffer and end) holding exactly the bits the spec returns. -/
theorem c7_mmr_fast_eq (L : Limits) (w h : Nat) (r : Reader)
    (hL : checkBitmapSize L w h .mmr r.pos = .ok ()) :
    ERel r.pos (fun (x : JBIG2.Bitmap × Reader) (z : Spec.Bitmap × List Bool) =>
        x.1.toSpec = z.1 ∧ (BitReader.ofReader x.2 .mmr).remBits = z.2 ∧ x.2.data = r.data ∧
          x.2.stop = r.stop)
      (JBIG2.Mmr.decode L w h r) (decode w h (BitReader.ofReader r .mmr).remBits) := by
  generalize hb0 : BitReader.ofReader r .mmr = b0
  unfold JBIG2.Mmr.decode
  rw [hL]
  simp only
  rw [hb0]
  unfold decode
  have hR := initialRows_rel r w h b0 hb0
  revert hR
  cases JBIG2.Mmr.decodeRows w h 0 (JBIG2.Bitmap.alloc w h false) #[] b0 with
  | error e =>
    cases decodeRows w b0.remBits.length h (List.replicate w false) b0.remBits with
    | error e' => intro hh; exact hh
    | ok z => intro hh; exact hh.elim
  | ok x =>
    cases decodeRows w b0.remBits.length h (List.replicate w false) b0.remBits with
    | error e' => intro hh; exact hh.elim
    | ok z =>
      intro hR
      obtain ⟨bm, b⟩ := x
      obtain ⟨rows, rest⟩ := z
      obtain ⟨g1, g2, g3, hb⟩ := hR
      simp only at g1 g2 g3 hb
      obtain ⟨e1, e2⟩ := skipEofb_rel b
      have hb' := hb.fwd e2
      obtain ⟨a1, a2, a3⟩ := toReader_align hb' r.stage .mmr
      refine ⟨g1, ?_, ?_, ?_⟩
      · rw [a1, e1, g2]
      · exact a2.trans (e2.1.trans (g3.1.trans (by rw [← hb0]; rfl)))
      · exact a3.trans (e2.2.1.trans (g3.2.1.trans (by rw [← hb0]; rfl)))

/-- C7 for required EOFB, including shifted offsets for short and incorrect markers. -/
theorem c7_mmr_fast_eq_terminated (L : Limits) (w h : Nat) (r : Reader)
    (hL : checkBitmapSize L w h .mmr r.pos = .ok ()) :
    ERel r.pos (fun (x : JBIG2.Bitmap × Reader) (z : Spec.Bitmap × List Bool) =>
        x.1.toSpec = z.1 ∧ (BitReader.ofReader x.2 .mmr).remBits = z.2 ∧ x.2.data = r.data ∧
          x.2.stop = r.stop)
      (JBIG2.Mmr.decodeTerminated L w h r)
      (decodeTerminated w h (BitReader.ofReader r .mmr).remBits) := by
  generalize hb0 : BitReader.ofReader r .mmr = b0
  unfold JBIG2.Mmr.decodeTerminated
  rw [hL]
  simp only
  rw [hb0]
  unfold decodeTerminated
  have hR := initialRows_rel r w h b0 hb0
  revert hR
  cases JBIG2.Mmr.decodeRows w h 0 (JBIG2.Bitmap.alloc w h false) #[] b0 with
  | error e =>
    cases decodeRows w b0.remBits.length h (List.replicate w false) b0.remBits with
    | error e' => intro hh; exact hh
    | ok z => intro hh; exact hh.elim
  | ok x =>
    cases decodeRows w b0.remBits.length h (List.replicate w false) b0.remBits with
    | error e' => intro hh; exact hh.elim
    | ok z =>
      intro hR
      obtain ⟨bm, b⟩ := x
      obtain ⟨rows, rest⟩ := z
      obtain ⟨g1, g2, g3, hb⟩ := hR
      simp only at g1 g2 g3 hb
      subst rest
      simp only
      by_cases hlen : b.bpos + 24 ≤ 8 * b.stop
      · have hbits : 24 ≤ b.remBits.length := by
          rw [BitReader.length_remBits]; unfold BitReader.bitsLeft; omega
        rw [dite_eq_left hlen, ite_eq_left hbits]
        have hiff := eofb_iff b hbits
        by_cases hp : JBIG2.Mmr.peekPad b 24 = 0x001001
        · rw [ite_eq_left (by simp [hp]), ite_eq_left (hiff.mpr hp)]
          obtain ⟨hf, hs⟩ := advance_spec b 24 hlen
          obtain ⟨a1, a2, a3⟩ := toReader_align (hb.fwd hf) r.stage .mmr
          refine ⟨g1, ?_, ?_, ?_⟩
          · rw [a1, hs]
          · exact a2.trans (hf.1.trans (g3.1.trans (by rw [← hb0]; rfl)))
          · exact a3.trans (hf.2.1.trans (g3.2.1.trans (by rw [← hb0]; rfl)))
        · rw [ite_eq_right (by simp [hp]), ite_eq_right (fun h' => hp (hiff.mp h'))]
          exact (shiftE_malformed hb 6).symm
      · have hbits : ¬ 24 ≤ b.remBits.length := by
          rw [BitReader.length_remBits]; unfold BitReader.bitsLeft; omega
        rw [dite_eq_right hlen, ite_eq_right hbits]
        exact (shiftE_truncated hb).symm

/-! ## Decoding inverts the reference encoder through bytes -/

/-- Eight bits survive packing into a byte. -/
private theorem byteBits_pack8 : ∀ a0 a1 a2 a3 a4 a5 a6 a7 : Bool,
    byteBits (UInt8.ofNat (bitsToNat 0 [a0, a1, a2, a3, a4, a5, a6, a7])) =
      [a0, a1, a2, a3, a4, a5, a6, a7] := by
  decide

/-- A list of eight bits survives packing into a byte. -/
private theorem byteBits_pack (c : List Bool) (hc : c.length = 8) :
    byteBits (UInt8.ofNat (bitsToNat 0 c)) = c := by
  match c, hc with
  | [a0, a1, a2, a3, a4, a5, a6, a7], _ => exact byteBits_pack8 a0 a1 a2 a3 a4 a5 a6 a7

/-- **Packing**: the bits of `packBits l` are `l` followed by zeros up to a byte boundary. -/
theorem bitsOfList_packBits : ∀ n (l : List Bool), l.length ≤ n →
    bitsOfList (JBIG2.Encode.Mmr.packBits l) = l ++ List.replicate ((8 - l.length % 8) % 8) false := by
  intro n
  induction n with
  | zero =>
    intro l hl
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    simp [JBIG2.Encode.Mmr.packBits, bitsOfList]
  | succ n ih =>
    intro l hl
    cases l with
    | nil => simp [JBIG2.Encode.Mmr.packBits, bitsOfList]
    | cons x xs =>
      rw [JBIG2.Encode.Mmr.packBits]
      simp only [bitsOfList, List.flatMap_cons]
      have hlen : ((x :: xs).take 8 ++ List.replicate (8 - ((x :: xs).take 8).length) false).length = 8 := by
        simp; omega
      rw [byteBits_pack _ hlen]
      have ih' := ih ((x :: xs).drop 8) (by simp at hl ⊢; omega)
      simp only [bitsOfList] at ih'
      rw [ih']
      by_cases h8 : 8 ≤ (x :: xs).length
      · have ht : ((x :: xs).take 8).length = 8 := by simp at h8 ⊢; omega
        rw [ht, Nat.sub_self, List.replicate_zero, List.append_nil, ← List.append_assoc,
          List.take_append_drop]
        congr 3
        simp at h8 ⊢; omega
      · have hd : (x :: xs).drop 8 = [] := List.drop_eq_nil_of_le (by omega)
        have ht : (x :: xs).take 8 = x :: xs := List.take_of_length_le (by omega)
        rw [hd, ht]
        simp only [List.length_nil, Nat.zero_mod, Nat.sub_zero, Nat.mod_self,
          List.replicate_zero, List.append_nil]
        congr 2
        simp at h8 ⊢; omega

/-- `EOFB` is 24 bits. -/
private theorem length_eofbCode : eofbCode.length = 24 := by decide

/-- **C7, round trip of the specification through bytes**: MMR decoding of the packed
encoding of a well-formed bitmap returns the bitmap, followed by the bytes `tail` that come
after it (any `tail` when the encoding ends with `EOFB`; without `EOFB`, a following byte
could begin with `EOFB` and is not allowed). -/
theorem c7_mmr_spec_roundTrip_tail (b : Spec.Bitmap) (hb : b.WF) (eofb : Bool)
    (tail : List UInt8) (ht : eofb = true ∨ tail = []) :
    decode b.width b.height (bitsOfList (JBIG2.Encode.Mmr.encodeBytes b eofb ++ tail)) =
      .ok (b, bitsOfList tail) := by
  obtain ⟨w, h, rows⟩ := b
  obtain ⟨hl, hw⟩ := hb
  simp only at hl hw
  subst hl
  simp only [JBIG2.Encode.Mmr.encodeBytes, bitsOfList_append]
  rw [bitsOfList_packBits _ _ (Nat.le_refl _)]
  simp only [JBIG2.Encode.Mmr.encode]
  generalize hE : (if eofb = true then eofbCode else []) = E
  generalize hP : List.replicate ((8 - (JBIG2.Encode.Mmr.encodeRows (List.replicate w false) rows ++
    E).length % 8) % 8) false = P
  generalize hX : bitsOfList tail = X
  have hassoc : JBIG2.Encode.Mmr.encodeRows (List.replicate w false) rows ++ E ++ P ++ X =
      JBIG2.Encode.Mmr.encodeRows (List.replicate w false) rows ++ (E ++ P ++ X) := by
    simp only [List.append_assoc]
  rw [hassoc]
  unfold decode
  rw [JBIG2.Encode.Mmr.decodeRows_encodeRows w _ rows _ _ hw]
  simp only [Except.ok.injEq, Prod.mk.injEq, true_and]
  have hPl : P.length = (8 - (JBIG2.Encode.Mmr.encodeRows (List.replicate w false) rows ++
      E).length % 8) % 8 := by rw [← hP]; simp
  have hskip : skipEofb (E ++ P ++ X) = P ++ X := by
    rcases ht with ht | ht
    · subst ht
      simp only [↓reduceIte] at hE
      subst hE
      unfold skipEofb
      rw [ite_eq_left (by rw [List.append_assoc]; exact List.prefix_append _ _), length_eofbCode,
        List.append_assoc, List.drop_left' length_eofbCode]
    · subst ht
      simp only [bitsOfList, List.flatMap_nil] at hX
      subst hX
      cases eofb
      · simp only [Bool.false_eq_true, ↓reduceIte] at hE
        subst hE
        unfold skipEofb
        rw [ite_eq_right]
        · simp
        · intro hp
          have := hp.length_le
          simp only [List.nil_append, List.append_nil, length_eofbCode] at this
          omega
      · simp only [↓reduceIte] at hE
        subst hE
        unfold skipEofb
        rw [ite_eq_left (by simp), length_eofbCode]
        simp only [List.append_nil]
        exact List.drop_left' length_eofbCode
  rw [hskip]
  unfold align
  simp only [List.length_append]
  have : (8 - ((JBIG2.Encode.Mmr.encodeRows (List.replicate w false) rows).length +
      (E.length + P.length + X.length) - (P.length + X.length)) % 8) % 8 = P.length := by
    rw [hPl]; simp only [List.length_append]; congr 2; omega
  rw [this, List.drop_left]

/-- **C7, round trip of the specification through bytes** (the task's statement): MMR
decoding of `encodeBytes b eofb` returns `b` and nothing after it. -/
theorem c7_mmr_spec_roundTrip (b : Spec.Bitmap) (hb : b.WF) (eofb : Bool) :
    decode b.width b.height (bitsOfList (JBIG2.Encode.Mmr.encodeBytes b eofb)) = .ok (b, []) := by
  have := c7_mmr_spec_roundTrip_tail b hb eofb [] (Or.inr rfl)
  simpa [bitsOfList] using this

/-- **C7, round trip of the fast decoder** (headline): for a well-formed bitmap whose size
passes the `Limits` check, the fast decoder on the bytes `encodeBytes b eofb ++ tail` returns
a bitmap that abstracts to `b`, and a reader at the start of `tail` (any `tail` after
`EOFB`; none without). -/
theorem c7_mmr_roundTrip (L : Limits) (b : Spec.Bitmap) (hb : b.WF) (eofb : Bool)
    (tail : List UInt8) (ht : eofb = true ∨ tail = [])
    (hL : checkBitmapSize L b.width b.height .mmr 0 = .ok ()) :
    ∃ bm r', JBIG2.Mmr.decode L b.width b.height
        (Reader.ofByteArray (pack (JBIG2.Encode.Mmr.encodeBytes b eofb ++ tail))) = .ok (bm, r') ∧
      bm.toSpec = b ∧ (BitReader.ofReader r' .mmr).remBits = bitsOfList tail := by
  have h := c7_mmr_fast_eq L b.width b.height
    (Reader.ofByteArray (pack (JBIG2.Encode.Mmr.encodeBytes b eofb ++ tail))) hL
  rw [BitReader.remBits_ofReader (rd_ofByteArray _ _),
    c7_mmr_spec_roundTrip_tail b hb eofb tail ht] at h
  revert h
  cases JBIG2.Mmr.decode L b.width b.height
      (Reader.ofByteArray (pack (JBIG2.Encode.Mmr.encodeBytes b eofb ++ tail))) with
  | error e => intro h; exact h.elim
  | ok x =>
    intro h
    obtain ⟨h1, h2, -, -⟩ := h
    exact ⟨x.1, x.2, rfl, h1, h2⟩

/-- Requiring EOFB on a terminated encoding preserves every following byte. -/
theorem c7_mmr_spec_roundTrip_tail_terminated (b : Spec.Bitmap) (hb : b.WF) (tail : List UInt8) :
    decodeTerminated b.width b.height (bitsOfList (JBIG2.Encode.Mmr.encodeBytes b true ++ tail)) =
      .ok (b, bitsOfList tail) := by
  rw [← c7_mmr_spec_roundTrip_tail b hb true tail (.inl rfl)]
  obtain ⟨w, h, rows⟩ := b
  obtain ⟨hl, hw⟩ := hb
  simp only at hl hw
  subst hl
  simp only [JBIG2.Encode.Mmr.encodeBytes, bitsOfList_append]
  rw [bitsOfList_packBits _ _ (Nat.le_refl _)]
  simp only [JBIG2.Encode.Mmr.encode, ↓reduceIte, List.append_assoc]
  unfold decodeTerminated decode
  rw [JBIG2.Encode.Mmr.decodeRows_encodeRows w _ rows _ _ hw]
  have hE : eofbCode.length = 24 := by decide
  simp [skipEofb, hE]

/-- The fast required-marker decoder inverts terminated encoding with any byte tail. -/
theorem c7_mmr_roundTrip_terminated (L : Limits) (b : Spec.Bitmap) (hb : b.WF)
    (tail : List UInt8)
    (hL : checkBitmapSize L b.width b.height .mmr 0 = .ok ()) :
    ∃ bm r', JBIG2.Mmr.decodeTerminated L b.width b.height
        (Reader.ofByteArray (pack (JBIG2.Encode.Mmr.encodeBytes b true ++ tail))) = .ok (bm, r') ∧
      bm.toSpec = b ∧ (BitReader.ofReader r' .mmr).remBits = bitsOfList tail := by
  have h := c7_mmr_fast_eq_terminated L b.width b.height
    (Reader.ofByteArray (pack (JBIG2.Encode.Mmr.encodeBytes b true ++ tail))) hL
  rw [BitReader.remBits_ofReader (rd_ofByteArray _ _),
    c7_mmr_spec_roundTrip_tail_terminated b hb tail] at h
  revert h
  cases JBIG2.Mmr.decodeTerminated L b.width b.height
      (Reader.ofByteArray (pack (JBIG2.Encode.Mmr.encodeBytes b true ++ tail))) with
  | error e => intro h; exact h.elim
  | ok x =>
    intro h
    obtain ⟨h1, h2, -, -⟩ := h
    exact ⟨x.1, x.2, rfl, h1, h2⟩

end JBIG2.Spec.MmrEquiv
