import JBIG2.Generic
import JBIG2Spec.MQEquiv

/-!
# C6, first half: the fast generic region decoder equals the specification

Plan.md §4 (C6: "the fast decoder equals the specification pixel by pixel, for all four
templates, every admissible adaptive-pixel position, with and without typical prediction and
skip"), §5.2 "Generic regions" (one invariant: the register equals the spec's context at
every pixel); T.88 6.2.5.3–6.2.5.4 (templates, AT pixels), 6.2.5.7 (decoding procedure,
TPGDON, USESKIP), Annex E (the MQ decoder, through C2). The second half (decoding inverts the
reference encoder) is `JBIG2.Spec.GenericRoundTrip.c6_generic_roundTrip`.

The fast decoder `JBIG2.Generic` (`JBIG2/Generic.lean`) is related to the specification
`JBIG2.Spec.Generic` loop by loop, under `Out start r R`: the fast bitmap abstracts to the
spec bitmap (`Bitmap.toSpec`) and the MQ decoders are related by C2's `Rel` (registers, data,
and `CxRel` on the **whole** context array — both sides index contexts by context value, so
C2's `decode_sim` applies to every decision directly, via `step_sim`).

* **General path** (`generalRow_sim`): `generalRow` reads `getI` at the spec offsets, so its
  context is `Spec.Generic.contextOf` of the abstraction (`contextOf_toSpec`); one decision per
  pixel by `step_sim`, `Bitmap.toSpec_set` for the write. Used for every non-nominal AT
  position and the extended template at non-nominal AT pixels.
* **Typical rows** (`copyRow_toSpec`): the byte copy of row `y − 1` is the spec's `copyLoop`
  (`copyRow_get`, `copyLoop_get`; padding bits are don't-care).
* **Fast path** (`fastRow_sim`), the register invariant `FastInv b B x y pd ppd ob` at pixel
  `(x, y)`, `B` the spec bitmap: `b` agrees with `B` except on the pending pixels
  `8 (x / 8) … x − 1` of row `y`; `pd`/`ppd` are `RowReg`s of rows `y − 1`/`y − 2` (bit
  `i ≥ x % 8` = pixel `x + 15 − i`, lower bits 0); bit `i` of `ob` = pixel `(x − 1 − i, y)`.
  It holds at the row start (`fastInv_start`: `rowStart` = bytes 0 and 1, `rowAbove_bits`
  from `bitAt_byteAt`), is kept by a pixel inside a byte (`fastInv_shift`) and at a byte
  boundary (`fastInv_load`: the byte written by `setByte`, the next bytes of the rows above
  loaded), and gives the spec bitmap at the row end (`toSpec_last`, the shifted partial
  byte). The context: `context_eq` — for the four nominal offset lists (the extended template
  at nominal AT has template 0's list) the masked registers `Shape.context` equal
  `contextOf B x y offs`, proved bit by bit (`context_testBit`, `contextOf_testBit`, 16 bits ×
  4 shapes by evaluation).
* **Rows** (`rowLoop_sim`): SLTP in the same context, `LTP` toggled the same way; then
  `copyRow`, `nominalRow` (when `shapeOf` found a shape) or `generalRow`.
  `nominalRow_eq` recovers `fastRow` by restoring the local MQ registers after each
  pixel, joining the byte column and bit index and recovering SKIP from the mask byte.

Headlines: `c6_generic_fast_rel` (`Option.Rel (Out start)` between `JBIG2.Generic.decode p d`
and `Spec.Generic.decode p.toSpec s cxs` — both `none` exactly when validation fails),
`c6_generic_fast_eq` (the bitmaps as `Option`s through `toSpec`), `c6_generic_fast_some`;
at the segment level `c6_decodeRegion` (a successful `decodeRegion` returns
`Spec.Generic.decodeFresh` of the region's coded bytes `[r.pos, r.stop)`) and
`c6_decodeRegion_complete` (with MMR = 0 and the size within `Limits`, `decodeRegion`
succeeds whenever the spec does — Plan §3 rule 5). No hypothesis on the parameters: every
template, every AT position the spec admits, TPGDON, skip, any size.
-/

namespace JBIG2.Spec.GenericEquiv

open JBIG2.MQ (Dec)
open JBIG2.Spec.MQEquiv (Rel decode_sim)
open JBIG2.Generic (Shape shapeOf nominalOffsets shape0 shape1 shape2 shape3)

/-! ## The relation and the per-pixel pieces -/

/-- The outcome relation of a decoder loop: the fast bitmap abstracts to the spec bitmap and
the MQ decoders are related as in C2 (`Rel`: registers, data and contexts). -/
def Out (start : Nat) (r : JBIG2.Bitmap × Dec)
    (R : Spec.Bitmap × Spec.MQ.State × Spec.MQ.Contexts) : Prop :=
  r.1.toSpec = R.1 ∧ Rel start r.2 R.2.1 R.2.2

/-- One decision (C2's `decode_sim` in the form `Dec.step`/`bit` that the loops use). -/
theorem step_sim {start : Nat} {d : Dec} {s : Spec.MQ.State} {cxs : Spec.MQ.Contexts}
    (h : Rel start d s cxs) (i : Nat) :
    (d.step i).bit = (Spec.MQ.decode s cxs i).1 ∧
      Rel start (d.step i) (Spec.MQ.decode s cxs i).2.1 (Spec.MQ.decode s cxs i).2.2 :=
  decode_sim h i

/-- The skip test reads the same bit through the abstraction. -/
theorem skipAt_toSpec (skip : Option JBIG2.Bitmap) (x y : Nat) :
    JBIG2.Generic.skipAt skip x y = Spec.Generic.skipAt (skip.map JBIG2.Bitmap.toSpec) x y := by
  cases skip <;>
    simp [JBIG2.Generic.skipAt, Spec.Generic.skipAt, JBIG2.Bitmap.toSpec_get]

/-- The general path's context is the spec's context of the abstracted bitmap. -/
theorem contextOf_toSpec (b : JBIG2.Bitmap) (x y : Nat) : ∀ offs : List (Int × Int),
    JBIG2.Generic.contextOf b x y offs = Spec.Generic.contextOf b.toSpec x y offs
  | [] => rfl
  | o :: os => by
    simp only [JBIG2.Generic.contextOf, Spec.Generic.contextOf, Spec.Generic.pixelAt,
      JBIG2.Bitmap.toSpec_getI, contextOf_toSpec b x y os]

/-! ## The general path -/

/-- **General path = `pixelLoop`.** `generalRow` from a related state gives the spec's
`pixelLoop` result on the abstracted bitmap, with related MQ decoders. -/
theorem generalRow_sim (start : Nat) (offs : List (Int × Int)) (skip : Option JBIG2.Bitmap)
    (y : Nat) : ∀ (n x : Nat) (b : JBIG2.Bitmap) (d : Dec) (s : Spec.MQ.State)
      (cxs : Spec.MQ.Contexts), Rel start d s cxs →
      Out start (JBIG2.Generic.generalRow offs skip y n x b d)
        (Spec.Generic.pixelLoop offs (skip.map JBIG2.Bitmap.toSpec) y n x b.toSpec s cxs)
  | 0, _, _, _, _, _, h => ⟨rfl, h⟩
  | n + 1, x, b, d, s, cxs, h => by
    unfold JBIG2.Generic.generalRow Spec.Generic.pixelLoop
    rw [← skipAt_toSpec]
    by_cases hs : JBIG2.Generic.skipAt skip x y = true
    · rw [ite_eq_left hs, ite_eq_left hs, ← JBIG2.Bitmap.toSpec_set]
      exact generalRow_sim start offs skip y n (x + 1) _ d s cxs h
    · rw [ite_eq_right hs, ite_eq_right hs, ← contextOf_toSpec]
      obtain ⟨e1, e2⟩ := step_sim h (JBIG2.Generic.contextOf b x y offs)
      generalize Spec.MQ.decode s cxs (JBIG2.Generic.contextOf b x y offs) = D at e1 e2
      obtain ⟨v, s', c'⟩ := D
      simp only at e1 e2 ⊢
      rw [← JBIG2.Bitmap.toSpec_set, ← e1]
      exact generalRow_sim start offs skip y n (x + 1) _ _ s' c' e2

/-! ## Typical rows -/

/-- `copyRow` keeps the dimensions. -/
theorem copyRow_dims (y : Nat) : ∀ (n c : Nat) (b : JBIG2.Bitmap),
    (JBIG2.Generic.copyRow y n c b).width = b.width ∧
      (JBIG2.Generic.copyRow y n c b).height = b.height
  | 0, _, _ => ⟨rfl, rfl⟩
  | n + 1, c, b => by
    unfold JBIG2.Generic.copyRow
    have := copyRow_dims y n (c + 1) (b.setByte y c (if y = 0 then 0 else b.rowByte (y - 1) c))
    simpa using this

/-- Pixels after `copyRow`: the pixels of row `y` in bytes `c … c + n − 1` inside the bitmap
read the pixel above (0 for row 0); every other pixel is unchanged. -/
theorem copyRow_get (y : Nat) : ∀ (n c : Nat) (b : JBIG2.Bitmap) (i j : Nat),
    (JBIG2.Generic.copyRow y n c b).get i j =
      if j = y ∧ c ≤ i / 8 ∧ i / 8 < c + n ∧ i < b.width ∧ y < b.height then
        (if y = 0 then false else b.get i (y - 1))
      else b.get i j
  | 0, c, b, i, j => by
    unfold JBIG2.Generic.copyRow
    rw [ite_eq_right (by omega)]
  | n + 1, c, b, i, j => by
    unfold JBIG2.Generic.copyRow
    rw [copyRow_get y n (c + 1)]
    simp only [JBIG2.Bitmap.width_setByte, JBIG2.Bitmap.height_setByte]
    by_cases h1 : j = y ∧ c + 1 ≤ i / 8 ∧ i / 8 < c + 1 + n ∧ i < b.width ∧ y < b.height
    · have h1' : j = y ∧ c ≤ i / 8 ∧ i / 8 < c + (n + 1) ∧ i < b.width ∧ y < b.height := by
        omega
      rw [ite_eq_left h1, ite_eq_left h1']
      by_cases hy : y = 0
      · simp only [hy, ↓reduceIte]
      · simp only [hy, ↓reduceIte]
        rw [JBIG2.Bitmap.get_setByte, ite_eq_right (by omega)]
    · rw [ite_eq_right h1, JBIG2.Bitmap.get_setByte]
      by_cases h2 : j = y ∧ i / 8 = c ∧ i < b.width ∧ y < b.height
      · have h2' : j = y ∧ c ≤ i / 8 ∧ i / 8 < c + (n + 1) ∧ i < b.width ∧ y < b.height := by
          omega
        rw [ite_eq_left h2, ite_eq_left h2']
        by_cases hy : y = 0
        · simp only [hy, ↓reduceIte, JBIG2.Bitmap.bitAt_zero]
        · simp only [hy, ↓reduceIte]
          rw [JBIG2.Bitmap.bitAt_rowByte _ _ _ (Nat.mod_lt _ (by omega)) (by omega)]
          congr 1; omega
      · have h2' : ¬ (j = y ∧ c ≤ i / 8 ∧ i / 8 < c + (n + 1) ∧ i < b.width ∧ y < b.height) := by
          omega
        rw [ite_eq_right h2, ite_eq_right h2']

/-- The spec's typical row, pixel by pixel. -/
theorem copyLoop_get (y : Nat) : ∀ (n x : Nat) (B : Spec.Bitmap), B.WF →
    (Spec.Generic.copyLoop y n x B).WF ∧ ∀ i j,
      (Spec.Generic.copyLoop y n x B).get i j =
        if j = y ∧ x ≤ i ∧ i < x + n ∧ i < B.width ∧ y < B.height then
          B.getI i ((y : Int) - 1)
        else B.get i j
  | 0, x, B, hB => ⟨hB, fun i j => by
      unfold Spec.Generic.copyLoop
      rw [ite_eq_right (by omega)]⟩
  | n + 1, x, B, hB => by
    unfold Spec.Generic.copyLoop
    obtain ⟨hw, hg⟩ := copyLoop_get y n (x + 1) _ (Spec.Bitmap.wf_set hB x y
      (B.getI x ((y : Int) - 1)))
    refine ⟨hw, fun i j => ?_⟩
    rw [hg]
    simp only [Spec.Bitmap.width_set, Spec.Bitmap.height_set]
    have hab : (B.set x y (B.getI x ((y : Int) - 1))).getI i ((y : Int) - 1) =
        B.getI i ((y : Int) - 1) := by
      simp only [Spec.Bitmap.getI_eq]
      split
      · rw [Spec.Bitmap.get_set hB, ite_eq_right (by omega)]
      · rfl
    by_cases h1 : j = y ∧ x + 1 ≤ i ∧ i < x + 1 + n ∧ i < B.width ∧ y < B.height
    · have h1' : j = y ∧ x ≤ i ∧ i < x + (n + 1) ∧ i < B.width ∧ y < B.height := by omega
      rw [ite_eq_left h1, ite_eq_left h1', hab]
    · rw [ite_eq_right h1, Spec.Bitmap.get_set hB]
      by_cases h2 : i = x ∧ j = y ∧ x < B.width ∧ y < B.height
      · have h2' : j = y ∧ x ≤ i ∧ i < x + (n + 1) ∧ i < B.width ∧ y < B.height := by omega
        obtain ⟨rfl, rfl, -, -⟩ := h2
        rw [ite_eq_left ⟨rfl, rfl, h2'.2.2.2.1, h2'.2.2.2.2⟩, ite_eq_left h2']
      · have h2' : ¬ (j = y ∧ x ≤ i ∧ i < x + (n + 1) ∧ i < B.width ∧ y < B.height) := by
          omega
        rw [ite_eq_right h2, ite_eq_right h2']

/-- **Typical row = `copyLoop`.** Copying the `⌈w/8⌉` bytes of row `y` from the row above is
the spec's pixel-by-pixel copy on the abstraction. -/
theorem copyRow_toSpec (y : Nat) (b : JBIG2.Bitmap) :
    (JBIG2.Generic.copyRow y (JBIG2.Bitmap.strideOf b.width) 0 b).toSpec =
      Spec.Generic.copyLoop y b.width 0 b.toSpec := by
  obtain ⟨hw, hg⟩ := copyLoop_get y b.width 0 b.toSpec (JBIG2.Bitmap.toSpec_wf b)
  obtain ⟨cw, ch⟩ := Spec.Generic.copyLoop_dims y b.width 0 b.toSpec
  obtain ⟨ew, eh⟩ := copyRow_dims y (JBIG2.Bitmap.strideOf b.width) 0 b
  apply Spec.Bitmap.ext (JBIG2.Bitmap.toSpec_wf _) hw (by simp [ew, cw]) (by simp [eh, ch])
  intro i j hi hj
  simp only [JBIG2.Bitmap.toSpec_width, JBIG2.Bitmap.toSpec_height, ew, eh] at hi hj
  rw [JBIG2.Bitmap.toSpec_get, copyRow_get, hg, JBIG2.Bitmap.toSpec_width,
    JBIG2.Bitmap.toSpec_height]
  by_cases h1 : j = y ∧ i < b.width ∧ y < b.height
  · have c1 : j = y ∧ 0 ≤ i / 8 ∧ i / 8 < 0 + JBIG2.Bitmap.strideOf b.width ∧ i < b.width ∧
        y < b.height := by unfold JBIG2.Bitmap.strideOf; omega
    have c2 : j = y ∧ 0 ≤ i ∧ i < 0 + b.width ∧ i < b.width ∧ y < b.height := by omega
    rw [ite_eq_left c1, ite_eq_left c2, JBIG2.Bitmap.toSpec_getI, JBIG2.Bitmap.getI_eq]
    by_cases hy : y = 0
    · have : ¬ (0 ≤ (i : Int) ∧ 0 ≤ (y : Int) - 1) := by omega
      rw [ite_eq_left hy, ite_eq_right this]
    · have : 0 ≤ (i : Int) ∧ 0 ≤ (y : Int) - 1 := by omega
      rw [ite_eq_right hy, ite_eq_left this]
      congr 1; omega
  · have c1 : ¬ (j = y ∧ 0 ≤ i / 8 ∧ i / 8 < 0 + JBIG2.Bitmap.strideOf b.width ∧ i < b.width ∧
        y < b.height) := by omega
    have c2 : ¬ (j = y ∧ 0 ≤ i ∧ i < 0 + b.width ∧ i < b.width ∧ y < b.height) := by omega
    rw [ite_eq_right c1, ite_eq_right c2, JBIG2.Bitmap.toSpec_get]

/-! ## The fast path: the context from the registers -/

/-- Bits of the fast-path context: mask bit `k` selects bit `k` of `ob`, bit `s1 + k` of
`pd` or bit `s2 + k` of `ppd`. -/
theorem context_testBit (sh : Shape) (pd ppd ob : UInt32) (k : Nat) :
    (sh.context pd ppd ob).toNat.testBit k =
      (((ob.toNat.testBit k && sh.m0.toNat.testBit k) ||
        (pd.toNat.testBit (sh.s1.toNat % 32 + k) && sh.m1.toNat.testBit k)) ||
        (ppd.toNat.testBit (sh.s2.toNat % 32 + k) && sh.m2.toNat.testBit k)) := by
  rw [JBIG2.Generic.Shape.context, UInt32.toNat_or, UInt32.toNat_or, UInt32.toNat_and,
    UInt32.toNat_and, UInt32.toNat_and, UInt32.toNat_shiftRight, UInt32.toNat_shiftRight,
    Nat.testBit_or, Nat.testBit_or, Nat.testBit_and, Nat.testBit_and, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_shiftRight]

/-- Bit `k` of the spec context is the pixel at offset `k` (0 past the list). -/
theorem contextOf_testBit (B : Spec.Bitmap) (x y : Nat) :
    ∀ (offs : List (Int × Int)) (k : Nat),
      (Spec.Generic.contextOf B x y offs).testBit k =
        match offs[k]? with
        | some o => Spec.Generic.pixelAt B x y o
        | none => false
  | [], k => by simp [Spec.Generic.contextOf]
  | o :: os, k => by
    have e : Spec.Generic.contextOf B x y (o :: os) =
        2 ^ 1 * Spec.Generic.contextOf B x y os + (Spec.Generic.pixelAt B x y o).toNat := by
      simp only [Spec.Generic.contextOf]; omega
    have hb : (Spec.Generic.pixelAt B x y o).toNat < 2 ^ 1 := by
      cases Spec.Generic.pixelAt B x y o <;> decide
    rw [e, Nat.testBit_two_pow_mul_add _ hb]
    cases k with
    | zero =>
      simp only [Nat.zero_lt_one, ↓reduceIte, List.getElem?_cons_zero]
      cases Spec.Generic.pixelAt B x y o <;> rfl
    | succ k =>
      simp only [Nat.add_one_lt_add_one_iff, Nat.not_lt_zero, ↓reduceIte, Nat.add_sub_cancel,
        List.getElem?_cons_succ]
      exact contextOf_testBit B x y os k

/-- What the fast-path context needs of the registers at pixel `(x, y)`: bit `i ≥ 8` of `pd`
(`ppd`) is pixel `(x + 15 − i)` of row `y − 1` (`y − 2`), bit `i` of `ob` is pixel
`(x − 1 − i, y)` (all of `B`, 0 outside). -/
structure Regs (B : Spec.Bitmap) (x y : Nat) (pd ppd ob : UInt32) : Prop where
  /-- The row above. -/
  pd : ∀ i, 8 ≤ i → i < 32 →
    pd.toNat.testBit i = B.getI ((x : Int) + 15 - (i : Int)) ((y : Int) - 1)
  /-- Two rows above. -/
  ppd : ∀ i, 8 ≤ i → i < 32 →
    ppd.toNat.testBit i = B.getI ((x : Int) + 15 - (i : Int)) ((y : Int) - 2)
  /-- The current row, left of `x`. -/
  ob : ∀ i, i < 32 → ob.toNat.testBit i = B.getI ((x : Int) - 1 - (i : Int)) (y : Int)

/-- A 16-bit constant has no bit at or above 16. -/
private theorem testBit_big {m k : Nat} (hm : m < 2 ^ 16) (hk : 16 ≤ k) : m.testBit k = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) hk))

/-- **The fast-path context is the spec's context** (the register invariant's conclusion):
for every nominal offset list with its shape (`shapeOf`), the masked registers form
`contextOf B x y offs`. Bit by bit, all four templates. -/
theorem context_eq {offs : List (Int × Int)} {sh : Shape} (hsh : shapeOf offs = some sh)
    {B : Spec.Bitmap} {x y : Nat} {pd ppd ob : UInt32} (h : Regs B x y pd ppd ob) :
    (sh.context pd ppd ob).toNat = Spec.Generic.contextOf B x y offs := by
  have hoffs : (offs = nominalOffsets .t0 ∧ sh = shape0) ∨
      (offs = nominalOffsets .t1 ∧ sh = shape1) ∨
      (offs = nominalOffsets .t2 ∧ sh = shape2) ∨ (offs = nominalOffsets .t3 ∧ sh = shape3) := by
    unfold shapeOf at hsh
    split at hsh
    · exact .inl ⟨by assumption, (Option.some.inj hsh).symm⟩
    split at hsh
    · exact .inr (.inl ⟨by assumption, (Option.some.inj hsh).symm⟩)
    split at hsh
    · exact .inr (.inr (.inl ⟨by assumption, (Option.some.inj hsh).symm⟩))
    split at hsh
    · exact .inr (.inr (.inr ⟨by assumption, (Option.some.inj hsh).symm⟩))
    cases hsh
  apply Nat.eq_of_testBit_eq
  intro k
  rw [context_testBit, contextOf_testBit]
  by_cases hk : k < 16
  · have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨
        k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
    rcases hoffs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [shape0, shape1, shape2, shape3, UInt32.reduceToNat, Nat.reduceMod,
      Nat.reduceAdd] <;>
    simp (disch := decide) only [h.pd, h.ppd, h.ob] <;>
    simp [Nat.testBit_eq_decide_div_mod_eq, Spec.Generic.pixelAt, nominalOffsets,
      Spec.Generic.Template.offsets, Spec.Generic.Template.nominalAT, Spec.Generic.Template.off] <;>
    (congr 1 <;> omega)
  · have hk' : 16 ≤ k := by omega
    have hlen : (offs).length ≤ 16 := by
      rcases hoffs with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
    have hm : sh.m0.toNat < 2 ^ 16 ∧ sh.m1.toNat < 2 ^ 16 ∧ sh.m2.toNat < 2 ^ 16 := by
      rcases hoffs with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
    rw [testBit_big hm.1 hk', testBit_big hm.2.1 hk', testBit_big hm.2.2 hk',
      List.getElem?_eq_none (by omega)]
    simp

/-! ## The fast path: register updates -/

/-- Bits of a left shift of a `UInt32` (by less than 32). -/
theorem shl_testBit (r s : UInt32) (hs : s.toNat < 32) (i : Nat) :
    (r <<< s).toNat.testBit i =
      (decide (i < 32) && (decide (i ≥ s.toNat) && r.toNat.testBit (i - s.toNat))) := by
  rw [UInt32.toNat_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.mod_eq_of_lt hs]

/-- Bits of the decoded pixel as a register value. -/
theorem bit_testBit (v : Bool) (i : Nat) :
    ((if v then 1 else 0 : UInt32)).toNat.testBit i = (decide (i = 0) && v) := by
  cases v <;> cases i <;> simp [Nat.testBit_zero, Nat.testBit_succ]

/-- A register's low byte, MSB first: bit `k` is register bit `7 − k`. -/
theorem bitAt_toUInt8 (v : UInt32) {k : Nat} (hk : k < 8) :
    JBIG2.Bitmap.bitAt v.toUInt8 k = v.toNat.testBit (7 - k) := by
  rw [JBIG2.Bitmap.bitAt_eq _ hk, UInt32.toNat_toUInt8, Nat.testBit_mod_two_pow,
    decide_eq_true (by omega : 7 - k < 8), Bool.true_and]

/-- A row register at column `x` (`pd` or `ppd`, `P` the row's pixels): bit `i ≥ x % 8` is
pixel `x + 15 − i`; the bits below `x % 8` (not loaded yet) are 0. -/
def RowReg (P : Int → Bool) (x : Nat) (r : UInt32) : Prop :=
  (∀ i, i < 32 → x % 8 ≤ i → r.toNat.testBit i = P ((x : Int) + 15 - (i : Int))) ∧
    (∀ i, i < x % 8 → r.toNat.testBit i = false)

/-- Inside a byte: one shift keeps the row-register invariant at the next column. -/
theorem rowReg_shift {P : Int → Bool} {x : Nat} {r : UInt32} (h : RowReg P x r)
    (hx : x % 8 ≠ 7) : RowReg P (x + 1) (r <<< 1) := by
  have h1 : (1 : UInt32).toNat = 1 := rfl
  constructor
  · intro i hi hxi
    rw [shl_testBit r 1 (by decide) i, h1, decide_eq_true hi,
      decide_eq_true (show i ≥ 1 by omega), Bool.true_and, Bool.true_and,
      h.1 (i - 1) (by omega) (by omega)]
    congr 1; omega
  · intro i hi
    rw [shl_testBit r 1 (by decide) i, h1]
    by_cases h0 : i = 0
    · subst h0; simp
    · rw [h.2 (i - 1) (by omega)]; simp

/-- At a byte boundary: shift, then load the byte `x / 8 + 2` of the row into the low
byte. -/
theorem rowReg_load {P : Int → Bool} {x : Nat} {r byte : UInt32} (h : RowReg P x r)
    (hx : x % 8 = 7) (hb : byte.toNat < 256)
    (hbits : ∀ i, i < 8 → byte.toNat.testBit i = P ((8 * (x / 8 + 2) + 7 - i : Nat) : Int)) :
    RowReg P (x + 1) ((r <<< 1) ||| byte) := by
  have h1 : (1 : UInt32).toNat = 1 := rfl
  have hx1 : (x + 1) % 8 = 0 := by omega
  constructor
  · intro i hi _
    rw [UInt32.toNat_or, Nat.testBit_or, shl_testBit r 1 (by decide) i, h1]
    by_cases h8 : 8 ≤ i
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb
          (Nat.pow_le_pow_right (by decide) h8 : 2 ^ 8 ≤ 2 ^ i)),
        decide_eq_true hi, decide_eq_true (show i ≥ 1 by omega), Bool.true_and, Bool.true_and,
        Bool.or_false, h.1 (i - 1) (by omega) (by omega)]
      congr 1; omega
    · rw [hbits i (by omega)]
      have : (decide (i < 32) && (decide (i ≥ 1) && r.toNat.testBit (i - 1))) = false := by
        by_cases h0 : i = 0
        · subst h0; simp
        · rw [h.2 (i - 1) (by omega)]; simp
      rw [this, Bool.false_or]
      congr 1; omega
  · intro i hi; omega

/-- At the start of a row: bytes 0 and 1 of the row, as `rowStart` loads them. -/
theorem rowReg_start {P : Int → Bool} {b0 b1 : UInt32} (hneg : ∀ z : Int, z < 0 → P z = false)
    (hb0 : b0.toNat < 256) (hb1 : b1.toNat < 256)
    (h0 : ∀ i, i < 8 → b0.toNat.testBit i = P ((8 * 0 + 7 - i : Nat) : Int))
    (h1 : ∀ i, i < 8 → b1.toNat.testBit i = P ((8 * 1 + 7 - i : Nat) : Int)) :
    RowReg P 0 ((b0 <<< 8) ||| b1) := by
  have e8 : (8 : UInt32).toNat = 8 := rfl
  constructor
  · intro i hi _
    rw [UInt32.toNat_or, Nat.testBit_or, shl_testBit b0 8 (by decide) i, e8]
    by_cases h8 : 8 ≤ i
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb1
          (Nat.pow_le_pow_right (by decide) h8 : 2 ^ 8 ≤ 2 ^ i)), Bool.or_false,
        decide_eq_true hi, decide_eq_true h8, Bool.true_and, Bool.true_and]
      by_cases h16 : i < 16
      · rw [h0 (i - 8) (by omega)]; congr 1; omega
      · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb0
            (Nat.pow_le_pow_right (by decide) (by omega) : 2 ^ 8 ≤ 2 ^ (i - 8))),
          hneg _ (by omega)]
    · rw [decide_eq_false (by omega : ¬ i ≥ 8), Bool.false_and, Bool.and_false, Bool.false_or,
        h1 i (by omega)]
      congr 1; omega
  · intro i hi; omega

/-- The bytes `rowAbove` loads: below 256, bit `i` = pixel `8c + 7 − i` of row `y − k`
(0 above row 0 and outside the bitmap). -/
theorem rowAbove_bits (b : JBIG2.Bitmap) (y k c : Nat) :
    (JBIG2.Generic.rowAbove b y k c).toNat < 256 ∧ ∀ i, i < 8 →
      (JBIG2.Generic.rowAbove b y k c).toNat.testBit i =
        b.getI ((8 * c + 7 - i : Nat) : Int) ((y : Int) - (k : Int)) := by
  unfold JBIG2.Generic.rowAbove
  by_cases hk : k ≤ y
  · rw [ite_eq_left hk, UInt8.toNat_toUInt32]
    refine ⟨UInt8.toNat_lt _, fun i hi => ?_⟩
    have e := JBIG2.Bitmap.bitAt_eq (b.byteAt (y - k) c) (show 7 - i < 8 by omega)
    rw [show 7 - (7 - i) = i by omega] at e
    rw [← e, JBIG2.Bitmap.bitAt_byteAt _ _ _ (by omega), JBIG2.Bitmap.getI_eq,
      ite_eq_left (by omega)]
    congr 1 <;> omega
  · rw [ite_eq_right hk]
    refine ⟨by decide, fun i _ => ?_⟩
    rw [JBIG2.Bitmap.getI_eq, ite_eq_right (by omega)]
    simp

/-! ## The fast path: the invariant -/

/-- Reading a spec bitmap after `set` at signed coordinates other than the written pixel. -/
theorem getI_set_ne {B : Spec.Bitmap} (hB : B.WF) (x y : Nat) (v : Bool) {i j : Int}
    (h : i ≠ (x : Int) ∨ j ≠ (y : Int)) : (B.set x y v).getI i j = B.getI i j := by
  simp only [Spec.Bitmap.getI_eq]
  split
  · rw [Spec.Bitmap.get_set hB, ite_eq_right (by omega)]
  · rfl

/-- The written pixel reads back at signed coordinates. -/
theorem getI_set_self {B : Spec.Bitmap} (hB : B.WF) {x y : Nat} (v : Bool) (hx : x < B.width)
    (hy : y < B.height) : (B.set x y v).getI (x : Int) (y : Int) = v := by
  rw [Spec.Bitmap.getI_eq, ite_eq_left (by omega), Spec.Bitmap.get_set hB,
    ite_eq_left (by omega)]

/-- **The register invariant of `fastRow`** at pixel `(x, y)` (the module doc of
`JBIG2/Generic.lean`): `B` is the spec bitmap at that point; the fast bitmap `b` agrees with
it except on the pending pixels `8 (x / 8) … x − 1` of row `y` (held in `ob`); `pd`, `ppd`
are row registers of rows `y − 1`, `y − 2` of `B`; bit `i` of `ob` is pixel `(x − 1 − i, y)`. -/
structure FastInv (b : JBIG2.Bitmap) (B : Spec.Bitmap) (x y : Nat) (pd ppd ob : UInt32) :
    Prop where
  /-- The spec bitmap is well formed. -/
  wf : B.WF
  /-- Same width. -/
  width : B.width = b.width
  /-- Same height. -/
  height : B.height = b.height
  /-- Agreement off the pending pixels. -/
  agree : ∀ i j, (j ≠ y ∨ i < 8 * (x / 8) ∨ x ≤ i) → b.get i j = B.get i j
  /-- The row above. -/
  pd : RowReg (fun i => B.getI i ((y : Int) - 1)) x pd
  /-- Two rows above. -/
  ppd : RowReg (fun i => B.getI i ((y : Int) - 2)) x ppd
  /-- The current row. -/
  ob : ∀ i, i < 32 → ob.toNat.testBit i = B.getI ((x : Int) - 1 - (i : Int)) (y : Int)

/-- The invariant gives what `context_eq` needs. -/
theorem FastInv.regs {b : JBIG2.Bitmap} {B : Spec.Bitmap} {x y : Nat} {pd ppd ob : UInt32}
    (h : FastInv b B x y pd ppd ob) : Regs B x y pd ppd ob :=
  ⟨fun i h8 hi => h.pd.1 i hi (by omega), fun i h8 hi => h.ppd.1 i hi (by omega), h.ob⟩

/-- Off row `y`, the fast bitmap reads as the spec bitmap (signed coordinates). -/
theorem getI_agree {b : JBIG2.Bitmap} {B : Spec.Bitmap} {y : Nat}
    (h : ∀ i j, j ≠ y → b.get i j = B.get i j) (i j : Int) (hj : j ≠ (y : Int)) :
    b.getI i j = B.getI i j := by
  rw [JBIG2.Bitmap.getI_eq, Spec.Bitmap.getI_eq]
  split
  · exact h _ _ (by omega)
  · rfl

/-- The new `ob` after decoding pixel `x` as `v`. -/
theorem ob_next {B : Spec.Bitmap} (hB : B.WF) {x y : Nat} {ob : UInt32}
    (hob : ∀ i, i < 32 → ob.toNat.testBit i = B.getI ((x : Int) - 1 - (i : Int)) (y : Int))
    (hx : x < B.width) (hy : y < B.height) (v : Bool) :
    ∀ i, i < 32 → ((ob <<< 1) ||| (if v then 1 else 0)).toNat.testBit i =
      (B.set x y v).getI (((x + 1 : Nat) : Int) - 1 - (i : Int)) (y : Int) := by
  have h1 : (1 : UInt32).toNat = 1 := rfl
  intro i hi
  rw [UInt32.toNat_or, Nat.testBit_or, shl_testBit ob 1 (by decide) i, h1, bit_testBit]
  by_cases h0 : i = 0
  · subst h0
    rw [show (((x + 1 : Nat) : Int) - 1 - ((0 : Nat) : Int)) = (x : Int) by omega,
      getI_set_self hB v hx hy]
    simp
  · rw [decide_eq_true hi, decide_eq_true (show i ≥ 1 by omega), decide_eq_false h0,
      Bool.false_and, Bool.or_false, Bool.true_and, Bool.true_and, hob (i - 1) (by omega),
      getI_set_ne hB x y v (.inl (by omega))]
    congr 1; omega

/-- Rows above row `y` of the spec bitmap are unchanged by writing pixel `(x, y)`. -/
theorem rowFun_set {B : Spec.Bitmap} (hB : B.WF) (x y : Nat) (v : Bool) (k : Int)
    (hk : 0 < k) : (fun i => (B.set x y v).getI i ((y : Int) - k)) =
      (fun i => B.getI i ((y : Int) - k)) := by
  funext i
  exact getI_set_ne hB x y v (.inr (by omega))

/-- Pixel `x` inside a byte (`x % 8 ≠ 7`): shift the three registers, nothing written. -/
theorem fastInv_shift {b : JBIG2.Bitmap} {B : Spec.Bitmap} {x y : Nat} {pd ppd ob : UInt32}
    (hI : FastInv b B x y pd ppd ob) (hx : x < b.width) (hy : y < b.height) (hj : x % 8 ≠ 7)
    (v : Bool) :
    FastInv b (B.set x y v) (x + 1) y (pd <<< 1) (ppd <<< 1)
      ((ob <<< 1) ||| (if v then 1 else 0)) := by
  have hB := hI.wf
  refine ⟨Spec.Bitmap.wf_set hB _ _ _, by simp [hI.width], by simp [hI.height], ?_, ?_, ?_, ?_⟩
  · intro i j hc
    rw [hI.agree i j (by omega), Spec.Bitmap.get_set hB, ite_eq_right (by omega)]
  · rw [rowFun_set hB x y v 1 (by decide)]; exact rowReg_shift hI.pd hj
  · rw [rowFun_set hB x y v 2 (by decide)]; exact rowReg_shift hI.ppd hj
  · exact ob_next hB hI.ob (by rw [hI.width]; exact hx) (by rw [hI.height]; exact hy) v

/-- Pixel `x` at the end of a byte (`x % 8 = 7`): write the byte, shift, load the next bytes
of the rows above. -/
theorem fastInv_load {b : JBIG2.Bitmap} {B : Spec.Bitmap} {x y : Nat} {pd ppd ob : UInt32}
    (hI : FastInv b B x y pd ppd ob) (hx : x < b.width) (hy : y < b.height) (hj : x % 8 = 7)
    (v : Bool) :
    let ob' := (ob <<< 1) ||| (if v then 1 else 0)
    let b' := b.setByte y (x / 8) ob'.toUInt8
    FastInv b' (B.set x y v) (x + 1) y
      ((pd <<< 1) ||| JBIG2.Generic.rowAbove b' y 1 (x / 8 + 2))
      ((ppd <<< 1) ||| JBIG2.Generic.rowAbove b' y 2 (x / 8 + 2)) ob' := by
  intro ob' b'
  have hB := hI.wf
  have hxB : x < B.width := by rw [hI.width]; exact hx
  have hyB : y < B.height := by rw [hI.height]; exact hy
  have hob' := ob_next hB hI.ob hxB hyB v
  -- agreement of `b'` with `B' = B.set x y v` everywhere but the (now empty) pending range
  have hag : ∀ i j, b'.get i j = (B.set x y v).get i j := by
    intro i j
    show (b.setByte y (x / 8) ob'.toUInt8).get i j = _
    rw [JBIG2.Bitmap.get_setByte]
    by_cases hin : j = y ∧ i / 8 = x / 8 ∧ i < b.width ∧ y < b.height
    · obtain ⟨rfl, hc, hiw, -⟩ := hin
      rw [ite_eq_left ⟨rfl, hc, hiw, hy⟩, bitAt_toUInt8 _ (Nat.mod_lt _ (by omega)),
        hob' _ (by omega), Spec.Bitmap.getI_eq, ite_eq_left (by omega)]
      congr 1; omega
    · rw [ite_eq_right hin]
      by_cases hout : i < b.width ∧ j < b.height
      · rw [hI.agree i j (by omega), Spec.Bitmap.get_set hB, ite_eq_right (by omega)]
      · rw [JBIG2.Bitmap.get_eq_false hout, Spec.Bitmap.get_eq_false
          (by simp only [Spec.Bitmap.width_set, Spec.Bitmap.height_set, hI.width, hI.height]
              exact hout)]
  have hrow : ∀ (k : Nat), 0 < k → ∀ c i, i < 8 →
      (JBIG2.Generic.rowAbove b' y k c).toNat.testBit i =
        B.getI ((8 * c + 7 - i : Nat) : Int) ((y : Int) - (k : Int)) := by
    intro k hk c i hi
    rw [(rowAbove_bits b' y k c).2 i hi,
      getI_agree (y := y) (fun i j _ => hag i j) _ _ (by omega),
      getI_set_ne hB x y v (.inr (by omega))]
  refine ⟨Spec.Bitmap.wf_set hB _ _ _, by simp [b', hI.width], by simp [b', hI.height],
    fun i j _ => hag i j, ?_, ?_, hob'⟩
  · rw [rowFun_set hB x y v 1 (by decide)]
    exact rowReg_load hI.pd hj (rowAbove_bits b' y 1 _).1 (fun i hi => hrow 1 (by decide) _ i hi)
  · rw [rowFun_set hB x y v 2 (by decide)]
    exact rowReg_load hI.ppd hj (rowAbove_bits b' y 2 _).1 (fun i hi => hrow 2 (by decide) _ i hi)

/-- The last pixel of the row (`x + 1 = GBW`): the final, partial byte is written shifted
into place, and the fast bitmap then abstracts to the spec's. -/
theorem toSpec_last {b : JBIG2.Bitmap} {B : Spec.Bitmap} {x y : Nat} {pd ppd ob : UInt32}
    (hI : FastInv b B x y pd ppd ob) (hx : x + 1 = b.width) (hy : y < b.height) (v : Bool) :
    (b.setByte y (x / 8)
        (((ob <<< 1) ||| (if v then 1 else 0)) <<< (7 - x % 8).toUInt32).toUInt8).toSpec =
      B.set x y v := by
  have hB := hI.wf
  have hxB : x < B.width := by rw [hI.width]; omega
  have hyB : y < B.height := by rw [hI.height]; exact hy
  have hob' := ob_next hB hI.ob hxB hyB v
  have hs : (7 - x % 8).toUInt32.toNat = 7 - x % 8 := by
    simp only [Nat.toUInt32, UInt32.toNat_ofNat']; omega
  apply Spec.Bitmap.ext (JBIG2.Bitmap.toSpec_wf _) (Spec.Bitmap.wf_set hB _ _ _)
    (by simp [hI.width]) (by simp [hI.height])
  intro i j hi hj
  simp only [JBIG2.Bitmap.toSpec_width, JBIG2.Bitmap.width_setByte, JBIG2.Bitmap.toSpec_height,
    JBIG2.Bitmap.height_setByte] at hi hj
  rw [JBIG2.Bitmap.toSpec_get, JBIG2.Bitmap.get_setByte]
  by_cases hin : j = y ∧ i / 8 = x / 8
  · obtain ⟨rfl, hc⟩ := hin
    rw [ite_eq_left ⟨rfl, hc, hi, hy⟩, bitAt_toUInt8 _ (Nat.mod_lt _ (by omega)),
      shl_testBit _ _ (by omega), hs, decide_eq_true (by omega : 7 - i % 8 < 32),
      decide_eq_true (by omega : 7 - i % 8 ≥ 7 - x % 8), Bool.true_and, Bool.true_and,
      hob' _ (by omega), Spec.Bitmap.getI_eq, ite_eq_left (by omega)]
    congr 1; omega
  · rw [ite_eq_right (by omega), hI.agree i j (by omega), Spec.Bitmap.get_set hB,
      ite_eq_right (by omega)]

/-- With no pending pixel (`x % 8 = 0`), the fast bitmap abstracts to the spec's. -/
theorem toSpec_aligned {b : JBIG2.Bitmap} {B : Spec.Bitmap} {x y : Nat} {pd ppd ob : UInt32}
    (hI : FastInv b B x y pd ppd ob) (hx : x % 8 = 0) : b.toSpec = B := by
  apply Spec.Bitmap.ext (JBIG2.Bitmap.toSpec_wf _) hI.wf (by simp [hI.width])
    (by simp [hI.height])
  intro i j _ _
  rw [JBIG2.Bitmap.toSpec_get, hI.agree i j (by omega)]

/-! ## The fast path: rows -/

/-- **Fast path = `pixelLoop`.** From the register invariant (`FastInv`) and related MQ
decoders, `fastRow` on the pixels `x … GBW − 1` of row `y` gives the spec's `pixelLoop`
result, with related decoders. -/
theorem fastRow_sim (start : Nat) {offs : List (Int × Int)} {sh : Shape}
    (hsh : shapeOf offs = some sh) (skip : Option JBIG2.Bitmap) (y : Nat) :
    ∀ (n x : Nat) (b : JBIG2.Bitmap) (d : Dec) (pd ppd ob : UInt32) (B : Spec.Bitmap)
      (s : Spec.MQ.State) (cxs : Spec.MQ.Contexts),
      FastInv b B x y pd ppd ob → Rel start d s cxs → x + n = b.width → y < b.height →
      (n = 0 → x % 8 = 0) →
      Out start (JBIG2.Generic.fastRow sh skip y n x b d pd ppd ob)
        (Spec.Generic.pixelLoop offs (skip.map JBIG2.Bitmap.toSpec) y n x B s cxs)
  | 0, x, b, d, pd, ppd, ob, B, s, cxs, hI, h, _, _, h0 => ⟨toSpec_aligned hI (h0 rfl), h⟩
  | n + 1, x, b, d, pd, ppd, ob, B, s, cxs, hI, h, hxn, hy, _ => by
    unfold JBIG2.Generic.fastRow Spec.Generic.pixelLoop
    rw [← skipAt_toSpec]
    dsimp only
    have hx : x < b.width := by omega
    have key : ∀ (v : Bool) (d' : Dec) (s' : Spec.MQ.State) (cxs' : Spec.MQ.Contexts),
        Rel start d' s' cxs' →
        Out start
          (if n = 0 then
            (b.setByte y (x / 8)
              (((ob <<< 1) ||| (if v then 1 else 0)) <<< (7 - x % 8).toUInt32).toUInt8, d')
          else if x % 8 = 7 then
            JBIG2.Generic.fastRow sh skip y n (x + 1)
              (b.setByte y (x / 8) ((ob <<< 1) ||| (if v then 1 else 0)).toUInt8) d'
              ((pd <<< 1) ||| JBIG2.Generic.rowAbove
                (b.setByte y (x / 8) ((ob <<< 1) ||| (if v then 1 else 0)).toUInt8) y 1
                (x / 8 + 2))
              ((ppd <<< 1) ||| JBIG2.Generic.rowAbove
                (b.setByte y (x / 8) ((ob <<< 1) ||| (if v then 1 else 0)).toUInt8) y 2
                (x / 8 + 2))
              ((ob <<< 1) ||| (if v then 1 else 0))
          else
            JBIG2.Generic.fastRow sh skip y n (x + 1) b d' (pd <<< 1) (ppd <<< 1)
              ((ob <<< 1) ||| (if v then 1 else 0)))
          (Spec.Generic.pixelLoop offs (skip.map JBIG2.Bitmap.toSpec) y n (x + 1)
            (B.set x y v) s' cxs') := by
      intro v d' s' cxs' hr
      by_cases hn : n = 0
      · subst hn
        rw [ite_eq_left rfl]
        exact ⟨toSpec_last hI (by omega) hy v, hr⟩
      · rw [ite_eq_right hn]
        by_cases hj : x % 8 = 7
        · rw [ite_eq_left hj]
          exact fastRow_sim start hsh skip y n (x + 1) _ d' _ _ _ _ s' cxs'
            (fastInv_load hI hx hy hj v) hr (by simp; omega) (by simpa using hy)
            (fun h => absurd h hn)
        · rw [ite_eq_right hj]
          exact fastRow_sim start hsh skip y n (x + 1) b d' _ _ _ _ s' cxs'
            (fastInv_shift hI hx hy hj v) hr (by omega) hy (fun h => absurd h hn)
    by_cases hs : JBIG2.Generic.skipAt skip x y = true
    · simp only [hs, ↓reduceIte]
      exact key false d s cxs h
    · simp only [hs, ↓reduceIte, Bool.false_eq_true]
      rw [context_eq hsh hI.regs]
      obtain ⟨e1, e2⟩ := step_sim h (Spec.Generic.contextOf B x y offs)
      generalize Spec.MQ.decode s cxs (Spec.Generic.contextOf B x y offs) = D at e1 e2
      obtain ⟨v, s', c'⟩ := D
      simp only at e1 e2 ⊢
      rw [← e1]
      exact key _ _ _ _ e2

/-- The invariant at the start of a row (`x = 0`, `rowStart` registers, `ob = 0`) holds with
`B = b.toSpec`. -/
theorem fastInv_start (b : JBIG2.Bitmap) (y : Nat) :
    FastInv b b.toSpec 0 y (JBIG2.Generic.rowStart b y 1) (JBIG2.Generic.rowStart b y 2) 0 := by
  have hrow : ∀ k : Nat, 0 < k →
      RowReg (fun i => b.toSpec.getI i ((y : Int) - (k : Int))) 0
        (JBIG2.Generic.rowStart b y k) := by
    intro k _
    unfold JBIG2.Generic.rowStart
    obtain ⟨l0, b0⟩ := rowAbove_bits b y k 0
    obtain ⟨l1, b1⟩ := rowAbove_bits b y k 1
    refine rowReg_start ?_ l0 l1 (fun i hi => ?_) (fun i hi => ?_)
    · intro z hz
      simp only [Spec.Bitmap.getI_eq]
      rw [ite_eq_right (by omega)]
    · rw [b0 i hi, JBIG2.Bitmap.toSpec_getI]
    · rw [b1 i hi, JBIG2.Bitmap.toSpec_getI]
  refine ⟨JBIG2.Bitmap.toSpec_wf b, rfl, rfl, fun i j _ => (JBIG2.Bitmap.toSpec_get b i j).symm,
    ?_, ?_, ?_⟩
  · have := hrow 1 (by decide); simpa using this
  · have := hrow 2 (by decide); simpa using this
  · intro i _
    rw [Spec.Bitmap.getI_eq, ite_eq_right (by omega)]
    simp

/-! ## Rows carrying local MQ registers -/

open JBIG2.Generic (registerStep registerLoop nominalRow fastRow)

/-- Reconstructing the decoder after one register decision gives the same
state as a scalar MQ step, including the context store on both exchanges. -/
private theorem registerStep_eq (d : Dec) (a c : UInt32) (bit : Bool) (i : Nat) :
    let (out, a', c', bit') := registerStep d a c i
    out.fastMps a' c' bit' = (d.fastMps a c bit).step i := by
  unfold Dec.fastMps
  simp only [registerStep, Dec.step, Dec.fastMps, Dec.renormExchange, MQEquiv.renormS_eq]
  split <;> rfl

private theorem maskedStep_eq (sk : Bool) (d : Dec) (a c : UInt32) (bit : Bool) (i : Nat) :
    let (out, a', c', bit') := if sk then (d, a, c, bit) else registerStep d a c i
    out.fastMps a' c' bit' =
      if sk then d.fastMps a c bit else (d.fastMps a c bit).step i := by
  cases sk
  · exact registerStep_eq d a c bit i
  · rfl

private theorem registerLoop_eq (sh : Shape) (skip : Option JBIG2.Bitmap) (y : Nat)
    (load : Nat → UInt8) (test : UInt8 → UInt32 → Bool)
    (mask : ∀ x : Nat, test (load (x / 8)) (x % 8).toUInt32 = JBIG2.Generic.skipAt skip x y)
    (n x : Nat) (b : JBIG2.Bitmap) (d : Dec) (pd ppd ob a c : UInt32) (bit : Bool) :
    registerLoop sh y load test n (x / 8) (x % 8).toUInt32 (load (x / 8)) b d pd ppd ob a c bit =
      fastRow sh skip y n x b (d.fastMps a c bit) pd ppd ob := by
  induction n generalizing x b d pd ppd ob a c bit with
  | zero => rfl
  | succ n ih =>
    rw [registerLoop, fastRow]
    dsimp only
    rw [mask]
    have h := maskedStep_eq (JBIG2.Generic.skipAt skip x y) d a c bit (sh.context pd ppd ob).toNat
    generalize (if JBIG2.Generic.skipAt skip x y then (d, a, c, bit) else
      registerStep d a c (sh.context pd ppd ob).toNat) = out at h ⊢
    obtain ⟨d', a', c', bit'⟩ := out
    dsimp only at h
    rw [← h]
    have hb : (d'.fastMps a' c' bit').bit = bit' := rfl
    have idx : ∀ j : Fin 8,
        (j.val.toUInt32 = 7 ↔ j.val = 7) ∧
        7 - j.val.toUInt32 = (7 - j.val).toUInt32 ∧
        j.val.toUInt32 + 1 = (j.val + 1).toUInt32 := by decide
    obtain ⟨atEnd, last, next⟩ := idx ⟨x % 8, by omega⟩
    simp only [hb, atEnd, last, next]
    split
    · rfl
    split
    · simpa only [show (0 : Nat).toUInt32 = 0 from rfl,
        show (x + 1) / 8 = x / 8 + 1 by omega, show (x + 1) % 8 = 0 by omega]
        using ih (x + 1) _ d' _ _ _ a' c' bit'
    · simpa only [show (x + 1) / 8 = x / 8 by omega, show (x + 1) % 8 = x % 8 + 1 by omega]
        using ih (x + 1) _ d' _ _ _ a' c' bit'

/-- Both nominal-row implementations give the same packed bitmap and decoder
as the per-pixel loop, for every starting state and input length. -/
theorem nominalRow_eq (sh : Shape) (skip : Option JBIG2.Bitmap) (y n x : Nat)
    (b : JBIG2.Bitmap) (d : Dec) (pd ppd ob : UInt32) :
    nominalRow sh skip y n x b d pd ppd ob = fastRow sh skip y n x b d pd ppd ob := by
  cases skip with
  | none =>
    exact registerLoop_eq sh none y (fun _ => 0) (fun _ _ => false) (fun _ => rfl)
      n x b d pd ppd ob d.a d.c d.bit
  | some sk =>
    refine registerLoop_eq sh (some sk) y (sk.byteAt y)
      (fun v j => (v >>> (7 - j).toUInt8) &&& 1 != 0) ?_ n x b d pd ppd ob d.a d.c d.bit
    intro i
    have sub : ∀ j : Fin 8, (7 - j.val.toUInt32).toUInt8 = (7 - j.val).toUInt8 := by decide
    rw [sub ⟨i % 8, by omega⟩]
    have h := JBIG2.Bitmap.bitAt_byteAt sk y (i / 8) (k := i % 8) (by omega)
    rw [show 8 * (i / 8) + i % 8 = i by omega] at h
    exact h

/-! ## Rows and the whole region -/

/-- **`rowLoop` = spec `rowLoop`.** Typical prediction (SLTP decoded in the same context,
`LTP` toggled the same way), typical rows (`copyRow_toSpec`), the fast path when `shapeOf`
found a shape (`fastRow_sim`) and the general path otherwise (`generalRow_sim`). -/
theorem rowLoop_sim (start : Nat) (t : Spec.Generic.Template) (offs : List (Int × Int))
    (tpgdon : Bool) (skip : Option JBIG2.Bitmap) (w : Nat) (shO : Option Shape)
    (hsh : shO = shapeOf offs) :
    ∀ (n y : Nat) (ltp : Bool) (b : JBIG2.Bitmap) (d : Dec) (s : Spec.MQ.State)
      (cxs : Spec.MQ.Contexts), Rel start d s cxs → b.width = w → y + n = b.height →
      Out start (JBIG2.Generic.rowLoop t.sltpContext offs shO tpgdon skip w n y ltp b d)
        (Spec.Generic.rowLoop t offs tpgdon (skip.map JBIG2.Bitmap.toSpec) w n y ltp b.toSpec
          s cxs)
  | 0, _, _, _, _, _, _, h, _, _ => ⟨rfl, h⟩
  | n + 1, y, ltp, b, d, s, cxs, h, hw, hy => by
    unfold JBIG2.Generic.rowLoop Spec.Generic.rowLoop
    dsimp only
    have hL : (if tpgdon then Bool.xor ltp (if tpgdon then d.step t.sltpContext else d).bit
          else ltp) = (Spec.Generic.ltpStep t tpgdon ltp s cxs).1 ∧
        Rel start (if tpgdon then d.step t.sltpContext else d)
          (Spec.Generic.ltpStep t tpgdon ltp s cxs).2.1
          (Spec.Generic.ltpStep t tpgdon ltp s cxs).2.2 := by
      cases tpgdon
      · exact ⟨rfl, h⟩
      · obtain ⟨e1, e2⟩ := step_sim h t.sltpContext
        simp only [↓reduceIte, Spec.Generic.ltpStep]
        exact ⟨by rw [e1], e2⟩
    obtain ⟨hl, hr⟩ := hL
    generalize Spec.Generic.ltpStep t tpgdon ltp s cxs = L at hl hr ⊢
    obtain ⟨l, s1, c1⟩ := L
    generalize (if tpgdon then d.step t.sltpContext else d) = d1 at hl hr ⊢
    simp only at hl hr ⊢
    rw [hl]
    by_cases hlt : l = true
    · rw [ite_eq_left hlt, ite_eq_left hlt]
      obtain ⟨ew, eh⟩ := copyRow_dims y (JBIG2.Bitmap.strideOf b.width) 0 b
      subst hw
      rw [← copyRow_toSpec]
      exact rowLoop_sim start t offs tpgdon skip _ shO hsh n (y + 1) l _ d1 s1 c1 hr ew
        (by omega)
    · rw [ite_eq_right hlt, ite_eq_right hlt]
      have hd := Spec.Generic.pixelLoop_dims offs (skip.map JBIG2.Bitmap.toSpec) y w 0 b.toSpec
        s1 c1
      cases shO with
      | some sh =>
        simp only [nominalRow_eq]
        have hf := fastRow_sim start hsh.symm skip y w 0 b d1 _ _ _ b.toSpec s1 c1
          (fastInv_start b y) hr (by omega) (by omega) (fun _ => rfl)
        generalize Spec.Generic.pixelLoop offs (skip.map JBIG2.Bitmap.toSpec) y w 0 b.toSpec
          s1 c1 = R at hf hd ⊢
        obtain ⟨B', s', c'⟩ := R
        obtain ⟨hb', hr'⟩ := hf
        simp only at hb' hr' hd ⊢
        rw [← hb'] at hd ⊢
        simp only [JBIG2.Bitmap.toSpec_width, JBIG2.Bitmap.toSpec_height] at hd
        exact rowLoop_sim start t offs tpgdon skip w (some sh) hsh n (y + 1) l _ _ s' c' hr'
          (by omega) (by omega)
      | none =>
        have hf := generalRow_sim start offs skip y w 0 b d1 s1 c1 hr
        generalize JBIG2.Generic.generalRow offs skip y w 0 b d1 = r at hf ⊢
        generalize Spec.Generic.pixelLoop offs (skip.map JBIG2.Bitmap.toSpec) y w 0 b.toSpec
          s1 c1 = R at hf hd ⊢
        obtain ⟨b', d'⟩ := r
        obtain ⟨B', s', c'⟩ := R
        obtain ⟨hb', hr'⟩ := hf
        simp only at hb' hr' hd ⊢
        subst hb'
        simp only [JBIG2.Bitmap.toSpec_width, JBIG2.Bitmap.toSpec_height] at hd
        exact rowLoop_sim start t offs tpgdon skip w none hsh n (y + 1) l b' d' s' c' hr'
          (by omega) (by omega)

/-! ## Headlines -/

/-- **C6, first half, relational form.** From MQ decoders related as in C2 (`Rel`: same
registers and data, contexts related by `CxRel` — the whole context array, as both
decoders index it by context value), the fast generic region decoder and the specification
both fail (`validate`) or both succeed, with the fast bitmap abstracting to the spec's and
the final decoders related. For every parameter set: all four templates and the extended
one, every admissible AT position (fast path at the nominal ones, general path elsewhere),
TPGDON on or off, with or without a skip mask, any size. -/
theorem c6_generic_fast_rel {start : Nat} (p : JBIG2.Generic.Params) {d : Dec}
    {s : Spec.MQ.State} {cxs : Spec.MQ.Contexts} (h : Rel start d s cxs) :
    Option.Rel (Out start) (JBIG2.Generic.decode p d) (Spec.Generic.decode p.toSpec s cxs) := by
  unfold JBIG2.Generic.decode Spec.Generic.decode
  rw [JBIG2.Generic.validate_toSpec]
  cases JBIG2.Generic.validate p with
  | none => exact .none
  | some v =>
    obtain ⟨t, offs⟩ := v
    refine .some ?_
    have e : Spec.Bitmap.new p.toSpec.width p.toSpec.height false =
        (JBIG2.Bitmap.alloc p.width p.height false).toSpec :=
      (JBIG2.Bitmap.toSpec_alloc _ _ _).symm
    rw [e]
    exact rowLoop_sim start t offs p.tpgdon p.skip p.width _ rfl p.height 0 false _ d s cxs h
      rfl (by simp)

/-- **C6, first half (`c6_generic_fast_eq`).** The fast decoder's bitmap, abstracted, is the
specification's: `decode p d` and `Spec.Generic.decode p.toSpec s cxs` are equal as `Option`s
of bitmaps through `toSpec`, from related MQ decoders. -/
theorem c6_generic_fast_eq {start : Nat} (p : JBIG2.Generic.Params) {d : Dec}
    {s : Spec.MQ.State} {cxs : Spec.MQ.Contexts} (h : Rel start d s cxs) :
    (JBIG2.Generic.decode p d).map (fun r => r.1.toSpec) =
      (Spec.Generic.decode p.toSpec s cxs).map (·.1) := by
  have hr := c6_generic_fast_rel p h
  generalize JBIG2.Generic.decode p d = A at hr ⊢
  generalize Spec.Generic.decode p.toSpec s cxs = B at hr ⊢
  cases hr with
  | none => rfl
  | some hr => simp only [Option.map_some, hr.1]

/-- C6 for a successful fast decode: the spec returns the abstracted bitmap and an MQ state
and contexts related to the fast decoder's (so a symbol dictionary can continue on both
sides). -/
theorem c6_generic_fast_some {start : Nat} {p : JBIG2.Generic.Params} {d : Dec}
    {s : Spec.MQ.State} {cxs : Spec.MQ.Contexts} (h : Rel start d s cxs) {b : JBIG2.Bitmap}
    {d' : Dec} (hd : JBIG2.Generic.decode p d = some (b, d')) :
    ∃ s' cxs', Spec.Generic.decode p.toSpec s cxs = some (b.toSpec, s', cxs') ∧
      Rel start d' s' cxs' := by
  have hr := c6_generic_fast_rel p h
  rw [hd] at hr
  generalize Spec.Generic.decode p.toSpec s cxs = B at hr ⊢
  cases hr with
  | some hr =>
    rename_i R
    exact ⟨R.2.1, R.2.2, by rw [hr.1], hr.2⟩

/-- The number of contexts agrees with the spec's (both are `2 ^ bits` of the validated
template). -/
theorem contextCount_toSpec (p : JBIG2.Generic.Params) :
    JBIG2.Generic.contextCount p = Spec.Generic.contextCount p.toSpec := rfl

/-- **C6 at the segment level.** A successful `decodeRegion` (MMR = 0) returns the bitmap the
specification decodes from the region's coded bytes `[r.pos, r.stop)` with fresh contexts
(`Spec.Generic.decodeFresh`), and a decoder related to the spec's final state. -/
theorem c6_decodeRegion (L : Limits) (hdr : GenericRegionHeader) (r : JBIG2.Reader)
    {b : JBIG2.Bitmap} {d' : Dec} (h : JBIG2.Generic.decodeRegion L hdr r = .ok (b, d')) :
    Spec.Generic.decodeFresh (JBIG2.Generic.Params.ofHeader hdr).toSpec
        (JBIG2.Spec.MQEquiv.segment r.data r.pos r.stop) = some b.toSpec ∧
      ∃ s' cxs', Rel r.pos d' s' cxs' := by
  have hd : JBIG2.Generic.decode (JBIG2.Generic.Params.ofHeader hdr)
      (Dec.ofReader r (JBIG2.MQ.freshContexts
        (JBIG2.Generic.contextCount (JBIG2.Generic.Params.ofHeader hdr)))) = some (b, d') := by
    unfold JBIG2.Generic.decodeRegion at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · cases h; assumption
  have hrel := JBIG2.Spec.MQEquiv.init_sim r.data r.pos r.stop _ _
    (JBIG2.Spec.MQEquiv.freshContexts_rel
      (JBIG2.Generic.contextCount (JBIG2.Generic.Params.ofHeader hdr)))
  obtain ⟨s', c', hs, hr⟩ := c6_generic_fast_some hrel hd
  refine ⟨?_, s', c', hr⟩
  unfold Spec.Generic.decodeFresh
  rw [← contextCount_toSpec, hs]
  rfl

/-- **Rule 5 at the segment level.** With MMR = 0 and a size within `Limits`, `decodeRegion`
succeeds whenever the specification decodes the region's coded bytes (and then, by
`c6_decodeRegion`, returns the spec's bitmap): no stream the spec accepts is refused. -/
theorem c6_decodeRegion_complete (L : Limits) (hdr : GenericRegionHeader) (r : JBIG2.Reader)
    (hm : hdr.flags.mmr = false)
    (hc : checkBitmapSize L hdr.region.width hdr.region.height .generic r.pos = .ok ())
    (hs : (Spec.Generic.decodeFresh (JBIG2.Generic.Params.ofHeader hdr).toSpec
        (JBIG2.Spec.MQEquiv.segment r.data r.pos r.stop)).isSome) :
    ∃ b d', JBIG2.Generic.decodeRegion L hdr r = .ok (b, d') := by
  have hrel := JBIG2.Spec.MQEquiv.init_sim r.data r.pos r.stop _ _
    (JBIG2.Spec.MQEquiv.freshContexts_rel
      (JBIG2.Generic.contextCount (JBIG2.Generic.Params.ofHeader hdr)))
  have hR := c6_generic_fast_rel (JBIG2.Generic.Params.ofHeader hdr) hrel
  unfold Spec.Generic.decodeFresh at hs
  rw [← contextCount_toSpec] at hs
  generalize Spec.Generic.decode _ _ _ = B at hR hs
  unfold JBIG2.Generic.decodeRegion
  simp only [hm, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
  have hc' : checkBitmapSize L (JBIG2.Generic.Params.ofHeader hdr).width
      (JBIG2.Generic.Params.ofHeader hdr).height .generic r.pos = .ok () := hc
  rw [hc']
  dsimp only
  have hR' : Option.Rel (Out r.pos) (JBIG2.Generic.decode (JBIG2.Generic.Params.ofHeader hdr)
      (Dec.ofReader r (JBIG2.MQ.freshContexts
        (JBIG2.Generic.contextCount (JBIG2.Generic.Params.ofHeader hdr))))) B := hR
  generalize JBIG2.Generic.decode (JBIG2.Generic.Params.ofHeader hdr)
      (Dec.ofReader r (JBIG2.MQ.freshContexts
        (JBIG2.Generic.contextCount (JBIG2.Generic.Params.ofHeader hdr)))) = A at hR' ⊢
  cases hR' with
  | none => simp at hs
  | @some a _ _ => exact ⟨a.1, a.2, rfl⟩

end JBIG2.Spec.GenericEquiv
