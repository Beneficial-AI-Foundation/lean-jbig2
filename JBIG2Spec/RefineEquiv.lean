import JBIG2.Refine
import JBIG2Spec.GenericEquiv

/-!
# C8, first half: the fast refinement decoder equals the specification

Plan.md §4 (C8: "the fast generic refinement decoder equals the specification for both
templates, with and without typical prediction"), §5.2 "Generic refinement regions"; T.88
6.3.5.3 (templates, Figures 12 and 13), 6.3.5.6 (decoding procedure, TPGRON, Figures 14–16),
Annex E (the MQ decoder, through C2). The second half (decoding inverts the reference encoder)
is `JBIG2.Spec.RefineRoundTrip.c8_refine_roundTrip`.

The fast decoder `JBIG2.Refine` (`JBIG2/Refine.lean`) is related to `JBIG2.Spec.Refine` loop by
loop under C6's outcome relation `GenericEquiv.Out` (bitmap through `Bitmap.toSpec`, MQ
decoders by C2's `Rel` on the whole context array), mirroring `JBIG2Spec/GenericEquiv.lean`:

* **General path** (`generalRow_sim`): `contextList` = `Spec.Refine.contextOf` and the
  implicit value = `Spec.Refine.implicitAt` on the abstraction (`contextOf_toSpec`,
  `implicitAt_toSpec`); one decision per non-implicit pixel (`step_sim`).
* **Fast path** (`fastRow_sim`): the region registers `pd`, `ob` and the pending-byte
  agreement are **exactly** C6's `FastInv` (reused with its row-`y − 2` register `ppd` as a
  ghost, updated as the generic decoder would: `fastInv_start/shift/load`, `toSpec_last`,
  `toSpec_aligned` apply unchanged, since `fastRow` loads `pd` and writes bytes exactly as
  `Generic.fastRow`). The reference registers satisfy `RefInv` (column `x − DX = 8c + jr`,
  `RefReg` bits `jr ≤ i < 24`): `refInv_start` (`refStart`, `Int` floor `/`, `%` by 8 for any
  DX), `refInv_shift` (`jr < 7`), `refInv_load` (`jr = 7`, byte `c + 2`, `refByte_bits` from
  `bitAt_byteAt`). Then `context_eq` (the masked registers = `Spec.Refine.contextOf`, bit by
  bit, both templates) and `implicit_eq` (the packed 3 × 3 window test = `implicitAt`, via
  `tri_eq` and the 512-case `window_tri`).
* **Rows** (`rowLoop_sim`): SLTP in the same context, `LTP` toggled the same way, then the
  fast or the general path. Rows are never copied.

Headlines: `c8_refine_fast_rel`, `c8_refine_fast_eq`, `c8_refine_fast_some`; at the segment
level `c8_decodeRegion` and `c8_decodeRegion_complete` (Plan §3 rule 5). No hypothesis on the
parameters.
-/

namespace JBIG2.Spec.RefineEquiv

open JBIG2.MQ (Dec)
open JBIG2.Spec.MQEquiv (Rel)
open JBIG2.Spec.GenericEquiv (Out step_sim)

/-- Three bits as a 3-bit `UInt32` (bit 0 = `a`): what `(r >>> 14) &&& 7` extracts. -/
def tri (a b c : Bool) : UInt32 :=
  (if a then 1 else 0) ||| (if b then 2 else 0) ||| (if c then 4 else 0)

/-- Bits 14–16 of a register, as `window` extracts them. -/
theorem tri_eq (r : UInt32) :
    (r >>> 14) &&& 7 = tri (r.toNat.testBit 14) (r.toNat.testBit 15) (r.toNat.testBit 16) := by
  apply UInt32.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro k
  rw [UInt32.toNat_and, UInt32.toNat_shiftRight, Nat.testBit_and, Nat.testBit_shiftRight]
  have h14 : (14 : UInt32).toNat % 32 = 14 := rfl
  rw [h14]
  generalize ha : r.toNat.testBit 14 = a
  generalize hb : r.toNat.testBit 15 = b
  generalize hc : r.toNat.testBit 16 = c
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k := by omega
  rcases this with rfl | rfl | rfl | hk
  · rw [ha]; cases a <;> cases b <;> cases c <;> decide
  · rw [hb]; cases a <;> cases b <;> cases c <;> decide
  · rw [hc]; cases a <;> cases b <;> cases c <;> decide
  · have h7 : (7 : UInt32).toNat.testBit k = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) hk))
    have ht : (tri a b c).toNat < 2 ^ 3 := by cases a <;> cases b <;> cases c <;> decide
    rw [h7, Bool.and_false,
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ht (Nat.pow_le_pow_right (by decide) hk))]

/-- The typical-prediction test on nine bits, by evaluation (512 cases): the fast
uniform test on the packed window (`0` or `0x1FF`, value `≠ 0`) is the spec's `window3.all`
test against the centre pixel `b1`, in `window3`'s order. -/
theorem window_tri (a0 a1 a2 b0 b1 b2 c0 c1 c2 : Bool) :
    (if (((tri a0 a1 a2) ||| ((tri b0 b1 b2) <<< 3) ||| ((tri c0 c1 c2) <<< 6)) == 0 ||
        ((tri a0 a1 a2) ||| ((tri b0 b1 b2) <<< 3) ||| ((tri c0 c1 c2) <<< 6)) == 0x1FF) then
      some (((tri a0 a1 a2) ||| ((tri b0 b1 b2) <<< 3) ||| ((tri c0 c1 c2) <<< 6)) != 0)
    else none) =
    (if (a2 == b1 && (a1 == b1 && (a0 == b1 && (b2 == b1 && (b1 == b1 && (b0 == b1 &&
        (c2 == b1 && (c1 == b1 && (c0 == b1 && true))))))))) then some b1 else none) := by
  revert a0 a1 a2 b0 b1 b2 c0 c1 c2
  decide


/-- The reference part of `contextList` is the spec's `refContext` on the abstraction. -/
theorem contextList_nil (b F : JBIG2.Bitmap) (x y rx ry : Int) : ∀ refs : List (Int × Int),
    JBIG2.Refine.contextList b F x y rx ry [] refs = Spec.Refine.refContext F.toSpec rx ry refs
  | [] => by simp [JBIG2.Refine.contextList, Spec.Refine.refContext]
  | o :: os => by
    simp only [JBIG2.Refine.contextList, Spec.Refine.refContext, JBIG2.Bitmap.toSpec_getI,
      contextList_nil b F x y rx ry os]

/-- `contextList` = region context + `2 ^ |region|` · reference context, on the
abstraction. -/
theorem contextList_eq (b F : JBIG2.Bitmap) (x y : Nat) (rx ry : Int) (refs : List (Int × Int)) :
    ∀ region : List (Int × Int),
    JBIG2.Refine.contextList b F x y rx ry region refs =
      Spec.Generic.contextOf b.toSpec x y region +
        2 ^ region.length * Spec.Refine.refContext F.toSpec rx ry refs
  | [] => by simp [contextList_nil, Spec.Generic.contextOf]
  | o :: os => by
    simp only [JBIG2.Refine.contextList, Spec.Generic.contextOf, Spec.Generic.pixelAt,
      JBIG2.Bitmap.toSpec_getI, contextList_eq b F x y rx ry refs os, List.length_cons,
      Nat.pow_succ', Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

/-- The general path's context is the spec's context of the abstracted bitmaps. -/
theorem contextOf_toSpec (b F : JBIG2.Bitmap) (dx dy : Int) (x y : Nat)
    (offs : Spec.Refine.Offsets) :
    JBIG2.Refine.contextOf b F dx dy x y offs =
      Spec.Refine.contextOf b.toSpec F.toSpec dx dy x y offs := by
  unfold JBIG2.Refine.contextOf Spec.Refine.contextOf
  exact contextList_eq _ _ _ _ _ _ _ _

/-- The general path's implicit value is the spec's on the abstracted reference. -/
theorem implicitAt_toSpec (F : JBIG2.Bitmap) (dx dy : Int) (ltp : Bool) (x y : Nat) :
    JBIG2.Refine.implicitAt F dx dy ltp x y = Spec.Refine.implicitAt F.toSpec dx dy ltp x y := by
  simp only [JBIG2.Refine.implicitAt, Spec.Refine.implicitAt, JBIG2.Refine.typicalValue,
    Spec.Refine.typicalValue, JBIG2.Bitmap.toSpec_getI]

/-- **General path = `pixelLoop`.** `generalRow` from related MQ decoders gives the spec's
`pixelLoop` result on the abstracted bitmaps (TPGRON implicit pixels included), with related
decoders. -/
theorem generalRow_sim (start : Nat) (offs : Spec.Refine.Offsets) (F : JBIG2.Bitmap)
    (dx dy : Int) (ltp : Bool) (y : Nat) :
    ∀ (n x : Nat) (b : JBIG2.Bitmap) (d : Dec) (s : Spec.MQ.State)
      (cxs : Spec.MQ.Contexts), Rel start d s cxs →
      Out start (JBIG2.Refine.generalRow offs F dx dy ltp y n x b d)
        (Spec.Refine.pixelLoop offs F.toSpec dx dy ltp y n x b.toSpec s cxs)
  | 0, _, _, _, _, _, h => ⟨rfl, h⟩
  | n + 1, x, b, d, s, cxs, h => by
    unfold JBIG2.Refine.generalRow Spec.Refine.pixelLoop
    rw [← implicitAt_toSpec]
    cases JBIG2.Refine.implicitAt F dx dy ltp x y with
    | some v =>
      simp only
      rw [← JBIG2.Bitmap.toSpec_set]
      exact generalRow_sim start offs F dx dy ltp y n (x + 1) _ d s cxs h
    | none =>
      simp only
      rw [← contextOf_toSpec]
      obtain ⟨e1, e2⟩ := step_sim h (JBIG2.Refine.contextOf b F dx dy x y offs)
      generalize Spec.MQ.decode s cxs (JBIG2.Refine.contextOf b F dx dy x y offs) = D at e1 e2
      obtain ⟨v, s', c'⟩ := D
      simp only at e1 e2 ⊢
      rw [← JBIG2.Bitmap.toSpec_set, ← e1]
      exact generalRow_sim start offs F dx dy ltp y n (x + 1) _ _ s' c' e2


open JBIG2.Spec.GenericEquiv (shl_testBit)

/-- A reference register at reference column `rx` with byte phase `jr` (`P` the reference row's
pixels): bit `i` (`jr ≤ i < 24`) is pixel `rx + 15 − i`; the bits below `jr` are 0. Bits
24–31 are not tracked (the start value leaves pixels of byte `c − 2` out of them). -/
def RefReg (P : Int → Bool) (rx : Int) (jr : Nat) (r : UInt32) : Prop :=
  (∀ i, i < 24 → jr ≤ i → r.toNat.testBit i = P (rx + 15 - (i : Int))) ∧
    (∀ i, i < jr → r.toNat.testBit i = false)

/-- Inside a reference byte (`jr < 7`): one shift moves to column `rx + 1`, phase `jr + 1`. -/
theorem refReg_shift {P : Int → Bool} {rx : Int} {jr : Nat} {r : UInt32} (h : RefReg P rx jr r)
    (hj : jr < 7) : RefReg P (rx + 1) (jr + 1) (r <<< 1) := by
  have h1 : (1 : UInt32).toNat = 1 := rfl
  constructor
  · intro i hi hxi
    rw [shl_testBit r 1 (by decide) i, h1, decide_eq_true (by omega : i < 32),
      decide_eq_true (show i ≥ 1 by omega), Bool.true_and, Bool.true_and,
      h.1 (i - 1) (by omega) (by omega)]
    congr 1; omega
  · intro i hi
    rw [shl_testBit r 1 (by decide) i, h1]
    by_cases h0 : i = 0
    · subst h0; simp
    · rw [h.2 (i - 1) (by omega)]; simp

/-- At the end of a reference byte (`jr = 7`): shift and load the next byte (phase 0). -/
theorem refReg_load {P : Int → Bool} {rx : Int} {r byte : UInt32} (h : RefReg P rx 7 r)
    (hb : byte.toNat < 256)
    (hbits : ∀ i, i < 8 → byte.toNat.testBit i = P (rx + 1 + 15 - (i : Int))) :
    RefReg P (rx + 1) 0 ((r <<< 1) ||| byte) := by
  have h1 : (1 : UInt32).toNat = 1 := rfl
  constructor
  · intro i hi _
    rw [UInt32.toNat_or, Nat.testBit_or, shl_testBit r 1 (by decide) i, h1]
    by_cases h8 : 8 ≤ i
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb
          (Nat.pow_le_pow_right (by decide) h8 : 2 ^ 8 ≤ 2 ^ i)),
        decide_eq_true (by omega : i < 32), decide_eq_true (show i ≥ 1 by omega), Bool.true_and,
        Bool.true_and, Bool.or_false, h.1 (i - 1) (by omega) (by omega)]
      congr 1; omega
    · rw [hbits i (by omega)]
      have : (decide (i < 32) && (decide (i ≥ 1) && r.toNat.testBit (i - 1))) = false := by
        by_cases h0 : i = 0
        · subst h0; simp
        · rw [h.2 (i - 1) (by omega)]; simp
      rw [this, Bool.false_or]
  · intro i hi; omega

/-- The bytes `refByte` loads: below 256, bit `i` = reference pixel `8c + 7 − i` of row `row`
(0 at negative rows or bytes and outside the bitmap). -/
theorem refByte_bits (F : JBIG2.Bitmap) (row c : Int) :
    (JBIG2.Refine.refByte F row c).toNat < 256 ∧ ∀ i, i < 8 →
      (JBIG2.Refine.refByte F row c).toNat.testBit i = F.getI (8 * c + 7 - (i : Int)) row := by
  unfold JBIG2.Refine.refByte
  rcases row with row | row <;> rcases c with c | c <;> dsimp only <;>
    (try simp only [Int.ofNat_eq_natCast])
  · simp only [UInt8.toNat_toUInt32]
    refine ⟨UInt8.toNat_lt _, fun i hi => ?_⟩
    have e := JBIG2.Bitmap.bitAt_eq (F.byteAt row c) (show 7 - i < 8 by omega)
    rw [show 7 - (7 - i) = i by omega] at e
    rw [← e, JBIG2.Bitmap.bitAt_byteAt _ _ _ (by omega), JBIG2.Bitmap.getI_eq,
      ite_eq_left (by omega)]
    congr 1 <;> omega
  all_goals
    refine ⟨by decide, fun i hi => ?_⟩
    rw [JBIG2.Bitmap.getI_eq, ite_eq_right (by omega)]
    simp

/-- `refStart` is a reference register at column `8c + jr`, phase `jr`. -/
theorem refReg_start (F : JBIG2.Bitmap) (row c : Int) (jr : Nat) (hj : jr < 8) :
    RefReg (fun i => F.getI i row) (8 * c + jr) jr (JBIG2.Refine.refStart F row c jr) := by
  obtain ⟨l1, b1⟩ := refByte_bits F row (c - 1)
  obtain ⟨l2, b2⟩ := refByte_bits F row c
  obtain ⟨l3, b3⟩ := refByte_bits F row (c + 1)
  have hs : jr.toUInt32.toNat = jr := by
    simp only [Nat.toUInt32, UInt32.toNat_ofNat']; omega
  have e8 : (8 : UInt32).toNat = 8 := rfl
  have e16 : (16 : UInt32).toNat = 16 := rfl
  unfold JBIG2.Refine.refStart
  generalize JBIG2.Refine.refByte F row (c - 1) = v1 at l1 b1
  generalize JBIG2.Refine.refByte F row c = v2 at l2 b2
  generalize JBIG2.Refine.refByte F row (c + 1) = v3 at l3 b3
  have big : ∀ (v : UInt32) (k : Nat), v.toNat < 256 → 8 ≤ k → v.toNat.testBit k = false :=
    fun v k hv hk => Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv
      (Nat.pow_le_pow_right (by decide : 2 > 0) hk : 2 ^ 8 ≤ 2 ^ k))
  constructor
  · intro i hi hji
    rw [shl_testBit _ jr.toUInt32 (by rw [hs]; omega), hs, decide_eq_true (by omega : i < 32),
      decide_eq_true (by omega : i ≥ jr), Bool.true_and, Bool.true_and,
      UInt32.toNat_or, UInt32.toNat_or, Nat.testBit_or, Nat.testBit_or,
      shl_testBit v1 16 (by decide), shl_testBit v2 8 (by decide), e8, e16]
    by_cases m8 : i - jr < 8
    · rw [decide_eq_false (by omega : ¬ i - jr ≥ 16), decide_eq_false (by omega : ¬ i - jr ≥ 8),
        b3 _ m8]
      simp only [Bool.and_false, Bool.false_and, Bool.false_or]
      congr 1; omega
    · by_cases m16 : i - jr < 16
      · rw [decide_eq_false (by omega : ¬ i - jr ≥ 16), decide_eq_true (by omega : i - jr ≥ 8),
          decide_eq_true (by omega : i - jr < 32), big v3 _ l3 (by omega), b2 _ (by omega)]
        simp only [Bool.and_false, Bool.false_and, Bool.false_or, Bool.true_and, Bool.or_false]
        congr 1; omega
      · rw [decide_eq_true (by omega : i - jr ≥ 16), decide_eq_true (by omega : i - jr ≥ 8),
          decide_eq_true (by omega : i - jr < 32), big v3 _ l3 (by omega),
          big v2 _ l2 (by omega), b1 _ (by omega)]
        simp only [Bool.and_false, Bool.true_and, Bool.or_false]
        congr 1; omega
  · intro i hi
    rw [shl_testBit _ jr.toUInt32 (by rw [hs]; omega), hs, decide_eq_false (by omega : ¬ i ≥ jr)]
    simp


/-- The reference half of the fast-path invariant at region pixel `x` (`ry = y − DY`): the
reference column `x − DX = 8c + jr` and the three registers of reference rows `ry − 1`,
`ry`, `ry + 1`. -/
structure RefInv (F : JBIG2.Bitmap) (dx ry : Int) (x jr : Nat) (c : Int) (rm r0 rp : UInt32) :
    Prop where
  /-- The reference column and its byte index and phase. -/
  phase : (x : Int) - dx = 8 * c + jr
  /-- The phase is a bit position in a byte. -/
  jr_lt : jr < 8
  /-- Reference row `ry − 1`. -/
  rm : RefReg (fun i => F.getI i (ry - 1)) ((x : Int) - dx) jr rm
  /-- Reference row `ry`. -/
  r0 : RefReg (fun i => F.getI i ry) ((x : Int) - dx) jr r0
  /-- Reference row `ry + 1`. -/
  rp : RefReg (fun i => F.getI i (ry + 1)) ((x : Int) - dx) jr rp

/-- The reference invariant at the start of a row: `c = (−DX) / 8`, `jr = (−DX) % 8` (`Int`
floor division), the three `refStart` registers. -/
theorem refInv_start (F : JBIG2.Bitmap) (dx ry : Int) :
    RefInv F dx ry 0 ((-dx) % 8).toNat ((-dx) / 8)
      (JBIG2.Refine.refStart F (ry - 1) ((-dx) / 8) ((-dx) % 8).toNat)
      (JBIG2.Refine.refStart F ry ((-dx) / 8) ((-dx) % 8).toNat)
      (JBIG2.Refine.refStart F (ry + 1) ((-dx) / 8) ((-dx) % 8).toNat) := by
  have hp : ((0 : Nat) : Int) - dx = 8 * ((-dx) / 8) + ((((-dx) % 8).toNat : Nat) : Int) := by
    omega
  have hj : ((-dx) % 8).toNat < 8 := by omega
  refine ⟨hp, hj, ?_, ?_, ?_⟩ <;> rw [hp] <;> exact refReg_start F _ _ _ hj

/-- The reference invariant after a pixel inside a reference byte. -/
theorem refInv_shift {F : JBIG2.Bitmap} {dx ry : Int} {x jr : Nat} {c : Int}
    {rm r0 rp : UInt32} (h : RefInv F dx ry x jr c rm r0 rp) (hj : jr ≠ 7) :
    RefInv F dx ry (x + 1) (jr + 1) c (rm <<< 1) (r0 <<< 1) (rp <<< 1) := by
  have e : ((x + 1 : Nat) : Int) - dx = ((x : Int) - dx) + 1 := by omega
  have hj' : jr < 7 := by have := h.jr_lt; omega
  refine ⟨by have := h.phase; omega, by omega, ?_, ?_, ?_⟩ <;> rw [e]
  · exact refReg_shift h.rm hj'
  · exact refReg_shift h.r0 hj'
  · exact refReg_shift h.rp hj'

/-- The reference invariant after a pixel at the end of a reference byte (byte `c + 2` loaded). -/
theorem refInv_load {F : JBIG2.Bitmap} {dx ry : Int} {x jr : Nat} {c : Int}
    {rm r0 rp : UInt32} (h : RefInv F dx ry x jr c rm r0 rp) (hj : jr = 7) :
    RefInv F dx ry (x + 1) 0 (c + 1)
      ((rm <<< 1) ||| JBIG2.Refine.refByte F (ry - 1) (c + 2))
      ((r0 <<< 1) ||| JBIG2.Refine.refByte F ry (c + 2))
      ((rp <<< 1) ||| JBIG2.Refine.refByte F (ry + 1) (c + 2)) := by
  subst hj
  have e : ((x + 1 : Nat) : Int) - dx = ((x : Int) - dx) + 1 := by omega
  have hph := h.phase
  have ld : ∀ (row : Int) (r : UInt32), RefReg (fun i => F.getI i row) ((x : Int) - dx) 7 r →
      RefReg (fun i => F.getI i row) ((x : Int) - dx + 1) 0
        ((r <<< 1) ||| JBIG2.Refine.refByte F row (c + 2)) := by
    intro row r hr
    obtain ⟨l, bs⟩ := refByte_bits F row (c + 2)
    refine refReg_load hr l (fun i hi => ?_)
    rw [bs i hi]
    congr 1; omega
  refine ⟨by omega, by omega, ?_, ?_, ?_⟩ <;> rw [e]
  · exact ld _ _ h.rm
  · exact ld _ _ h.r0
  · exact ld _ _ h.rp


open JBIG2.Refine (Shape shapeOf nominalOffsets shape0 shape1)

/-- What the fast-path context and window need of the registers at pixel `(x, y)`: `pd`
(bits ≥ 8) row `y − 1` of `B`, `ob` row `y` left of `x`, `rm`/`r0`/`rp` (bits 8–23) reference
rows `y − DY − 1`, `y − DY`, `y − DY + 1` around column `x − DX`. -/
structure Regs (B F : Spec.Bitmap) (dx dy : Int) (x y : Nat) (pd ob rm r0 rp : UInt32) :
    Prop where
  /-- The region row above. -/
  pd : ∀ i, 8 ≤ i → i < 32 →
    pd.toNat.testBit i = B.getI ((x : Int) + 15 - (i : Int)) ((y : Int) - 1)
  /-- The current region row, left of `x`. -/
  ob : ∀ i, i < 32 → ob.toNat.testBit i = B.getI ((x : Int) - 1 - (i : Int)) (y : Int)
  /-- Reference row `y − DY − 1`. -/
  rm : ∀ i, 8 ≤ i → i < 24 →
    rm.toNat.testBit i = F.getI ((x : Int) - dx + 15 - (i : Int)) ((y : Int) - dy - 1)
  /-- Reference row `y − DY`. -/
  r0 : ∀ i, 8 ≤ i → i < 24 →
    r0.toNat.testBit i = F.getI ((x : Int) - dx + 15 - (i : Int)) ((y : Int) - dy)
  /-- Reference row `y − DY + 1`. -/
  rp : ∀ i, 8 ≤ i → i < 24 →
    rp.toNat.testBit i = F.getI ((x : Int) - dx + 15 - (i : Int)) ((y : Int) - dy + 1)

/-- The invariants (`FastInv` of the generic decoder for the region registers, `RefInv`) give
`Regs`. -/
theorem regs_of {b : JBIG2.Bitmap} {B : Spec.Bitmap} {F : JBIG2.Bitmap} {dx dy : Int}
    {x y jr : Nat} {c : Int} {pd ppd ob rm r0 rp : UInt32}
    (hI : JBIG2.Spec.GenericEquiv.FastInv b B x y pd ppd ob)
    (hR : RefInv F dx ((y : Int) - dy) x jr c rm r0 rp) :
    Regs B F.toSpec dx dy x y pd ob rm r0 rp := by
  have hj := hR.jr_lt
  refine ⟨fun i h8 hi => hI.pd.1 i hi (by omega), hI.ob, fun i h8 hi => ?_, fun i h8 hi => ?_,
    fun i h8 hi => ?_⟩
  · rw [JBIG2.Bitmap.toSpec_getI]; exact hR.rm.1 i hi (by omega)
  · rw [JBIG2.Bitmap.toSpec_getI]; exact hR.r0.1 i hi (by omega)
  · rw [JBIG2.Bitmap.toSpec_getI]; exact hR.rp.1 i hi (by omega)

/-- Bits of the fast-path context, register by register. -/
theorem context_testBit (sh : Shape) (pd ob rm r0 rp : UInt32) (k : Nat) :
    (sh.context pd ob rm r0 rp).toNat.testBit k =
      (((((ob.toNat.testBit k && (1 : UInt32).toNat.testBit k) ||
        (pd.toNat.testBit ((13 : UInt32).toNat % 32 + k) && (0xE : UInt32).toNat.testBit k)) ||
        (rp.toNat.testBit (sh.sp.toNat % 32 + k) && sh.mp.toNat.testBit k)) ||
        (r0.toNat.testBit (sh.s0.toNat % 32 + k) && sh.m0.toNat.testBit k)) ||
        (rm.toNat.testBit (sh.sm.toNat % 32 + k) && sh.mm.toNat.testBit k)) := by
  simp only [JBIG2.Refine.Shape.context, UInt32.toNat_or, UInt32.toNat_and,
    UInt32.toNat_shiftRight, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight]

/-- Bit `k` of the spec's reference context is the reference pixel at offset `k`. -/
theorem refContext_testBit (F : Spec.Bitmap) (rx ry : Int) :
    ∀ (offs : List (Int × Int)) (k : Nat),
      (Spec.Refine.refContext F rx ry offs).testBit k =
        match offs[k]? with
        | some o => F.getI (rx + o.1) (ry + o.2)
        | none => false
  | [], k => by simp [Spec.Refine.refContext]
  | o :: os, k => by
    have e : Spec.Refine.refContext F rx ry (o :: os) =
        2 ^ 1 * Spec.Refine.refContext F rx ry os + (F.getI (rx + o.1) (ry + o.2)).toNat := by
      simp only [Spec.Refine.refContext]; omega
    have hb : (F.getI (rx + o.1) (ry + o.2)).toNat < 2 ^ 1 := by
      cases F.getI (rx + o.1) (ry + o.2) <;> decide
    rw [e, Nat.testBit_two_pow_mul_add _ hb]
    cases k with
    | zero =>
      simp only [Nat.zero_lt_one, ↓reduceIte, List.getElem?_cons_zero]
      cases F.getI (rx + o.1) (ry + o.2) <;> rfl
    | succ k =>
      simp only [Nat.add_one_lt_add_one_iff, Nat.not_lt_zero, ↓reduceIte, Nat.add_sub_cancel,
        List.getElem?_cons_succ]
      exact refContext_testBit F rx ry os k

/-- Bit `k` of the spec context: region offset `k`, or reference offset `k − |region|`. -/
theorem contextOf_testBit (B F : Spec.Bitmap) (dx dy : Int) (x y : Nat)
    (offs : Spec.Refine.Offsets) (k : Nat) :
    (Spec.Refine.contextOf B F dx dy x y offs).testBit k =
      if k < offs.region.length then
        (match offs.region[k]? with
          | some o => Spec.Generic.pixelAt B x y o
          | none => false)
      else
        (match offs.reference[k - offs.region.length]? with
          | some o => F.getI ((x : Int) - dx + o.1) ((y : Int) - dy + o.2)
          | none => false) := by
  unfold Spec.Refine.contextOf
  rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ (Spec.Generic.contextOf_lt B x y _),
    JBIG2.Spec.GenericEquiv.contextOf_testBit, refContext_testBit]
  rfl

/-- A 16-bit constant has no bit at or above 16. -/
private theorem testBit_big {m k : Nat} (hm : m < 2 ^ 16) (hk : 16 ≤ k) : m.testBit k = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) hk))

/-- **The fast-path context is the spec's context**: for both nominal offset lists with their
shape (`shapeOf`), `Shape.context` of the registers is `Spec.Refine.contextOf`. Bit by bit,
both templates. -/
theorem context_eq {offs : Spec.Refine.Offsets} {sh : Shape} (hsh : shapeOf offs = some sh)
    {B F : Spec.Bitmap} {dx dy : Int} {x y : Nat} {pd ob rm r0 rp : UInt32}
    (h : Regs B F dx dy x y pd ob rm r0 rp) :
    (sh.context pd ob rm r0 rp).toNat = Spec.Refine.contextOf B F dx dy x y offs := by
  have hoffs : (offs = nominalOffsets .t0 ∧ sh = shape0) ∨
      (offs = nominalOffsets .t1 ∧ sh = shape1) := by
    unfold shapeOf at hsh
    split at hsh
    · exact .inl ⟨by assumption, (Option.some.inj hsh).symm⟩
    split at hsh
    · exact .inr ⟨by assumption, (Option.some.inj hsh).symm⟩
    cases hsh
  apply Nat.eq_of_testBit_eq
  intro k
  rw [context_testBit, contextOf_testBit]
  by_cases hk : k < 16
  · have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨
        k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
    rcases hoffs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [shape0, shape1, UInt32.reduceToNat, Nat.reduceMod, Nat.reduceAdd] <;>
    simp (disch := decide) only [h.pd, h.ob, h.rm, h.r0, h.rp] <;>
    simp [Nat.testBit_eq_decide_div_mod_eq, Spec.Generic.pixelAt, nominalOffsets,
      Spec.Refine.Template.offsets, Spec.Refine.Template.nominalAT,
      Spec.Refine.Template.off] <;>
    (congr 1 <;> omega)
  · have hk' : 16 ≤ k := by omega
    have hm : sh.mp.toNat < 2 ^ 16 ∧ sh.m0.toNat < 2 ^ 16 ∧ sh.mm.toNat < 2 ^ 16 := by
      rcases hoffs with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
    have hlen : offs.region.length = 4 ∧ offs.reference.length ≤ 9 := by
      rcases hoffs with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
    rw [testBit_big hm.1 hk', testBit_big hm.2.1 hk', testBit_big hm.2.2 hk',
      testBit_big (by decide : (1 : UInt32).toNat < 2 ^ 16) hk',
      testBit_big (by decide : (0xE : UInt32).toNat < 2 ^ 16) hk', hlen.1,
      ite_eq_right (by omega), List.getElem?_eq_none (by omega)]
    simp


/-- **The fast typical-prediction test is the spec's**: `implicitAt` is `some (w ≠ 0)` exactly
when `LTP` and the packed window `w` is `0` or `0x1FF`. -/
theorem implicit_eq {B F : Spec.Bitmap} {dx dy : Int} {x y : Nat} {pd ob rm r0 rp : UInt32}
    (h : Regs B F dx dy x y pd ob rm r0 rp) (ltp : Bool) :
    Spec.Refine.implicitAt F dx dy ltp x y =
      if (ltp && (JBIG2.Refine.window rm r0 rp == 0 || JBIG2.Refine.window rm r0 rp == 0x1FF))
      then some (JBIG2.Refine.window rm r0 rp != 0) else none := by
  have a0 : rm.toNat.testBit 14 = F.getI ((x : Int) - dx + 1) ((y : Int) - dy + -1) := by
    rw [h.rm 14 (by decide) (by decide)]; congr 1 <;> omega
  have a1 : rm.toNat.testBit 15 = F.getI ((x : Int) - dx + 0) ((y : Int) - dy + -1) := by
    rw [h.rm 15 (by decide) (by decide)]; congr 1 <;> omega
  have a2 : rm.toNat.testBit 16 = F.getI ((x : Int) - dx + -1) ((y : Int) - dy + -1) := by
    rw [h.rm 16 (by decide) (by decide)]; congr 1 <;> omega
  have b0 : r0.toNat.testBit 14 = F.getI ((x : Int) - dx + 1) ((y : Int) - dy + 0) := by
    rw [h.r0 14 (by decide) (by decide)]; congr 1 <;> omega
  have b1 : r0.toNat.testBit 15 = F.getI ((x : Int) - dx) ((y : Int) - dy) := by
    rw [h.r0 15 (by decide) (by decide)]; congr 1 <;> omega
  have b1' : F.getI ((x : Int) - dx + 0) ((y : Int) - dy + 0) =
      F.getI ((x : Int) - dx) ((y : Int) - dy) := by
    congr 1 <;> omega
  have b2 : r0.toNat.testBit 16 = F.getI ((x : Int) - dx + -1) ((y : Int) - dy + 0) := by
    rw [h.r0 16 (by decide) (by decide)]; congr 1 <;> omega
  have c0 : rp.toNat.testBit 14 = F.getI ((x : Int) - dx + 1) ((y : Int) - dy + 1) := by
    rw [h.rp 14 (by decide) (by decide)]; congr 1 <;> omega
  have c1 : rp.toNat.testBit 15 = F.getI ((x : Int) - dx + 0) ((y : Int) - dy + 1) := by
    rw [h.rp 15 (by decide) (by decide)]; congr 1 <;> omega
  have c2 : rp.toNat.testBit 16 = F.getI ((x : Int) - dx + -1) ((y : Int) - dy + 1) := by
    rw [h.rp 16 (by decide) (by decide)]; congr 1 <;> omega
  unfold JBIG2.Refine.window
  rw [tri_eq rm, tri_eq r0, tri_eq rp, a0, a1, a2, b0, b1, b2, c0, c1, c2]
  cases ltp
  · simp [Spec.Refine.implicitAt]
  · simp only [Spec.Refine.implicitAt, Spec.Refine.typicalValue, Spec.Refine.window3,
      List.all_cons, List.all_nil, Bool.true_and, ↓reduceIte, b1']
    rw [window_tri]


open JBIG2.Spec.GenericEquiv (FastInv fastInv_load fastInv_shift toSpec_last toSpec_aligned
  fastInv_start)

/-- **Fast path = `pixelLoop`.** From the region invariant (`FastInv` of `GenericEquiv`; its
`ppd` register is a ghost here, updated as the generic decoder would and never read), the
reference invariant (`RefInv`) and related MQ decoders, `fastRow` on pixels `x … GRW − 1` of
row `y` gives the spec's `pixelLoop` result, with related decoders. -/
theorem fastRow_sim (start : Nat) {offs : Spec.Refine.Offsets} {sh : Shape}
    (hsh : shapeOf offs = some sh) (F : JBIG2.Bitmap) (dx dy : Int) (ltp : Bool) (y : Nat) :
    ∀ (n x jr : Nat) (c : Int) (b : JBIG2.Bitmap) (d : Dec) (pd ppd ob rm r0 rp : UInt32)
      (B : Spec.Bitmap) (s : Spec.MQ.State) (cxs : Spec.MQ.Contexts),
      FastInv b B x y pd ppd ob → RefInv F dx ((y : Int) - dy) x jr c rm r0 rp →
      Rel start d s cxs → x + n = b.width → y < b.height → (n = 0 → x % 8 = 0) →
      Out start (JBIG2.Refine.fastRow sh F ltp y ((y : Int) - dy) n x jr c b d pd ob rm r0 rp)
        (Spec.Refine.pixelLoop offs F.toSpec dx dy ltp y n x B s cxs)
  | 0, x, _, _, b, d, pd, ppd, ob, _, _, _, B, s, cxs, hI, _, h, _, _, h0 =>
    ⟨toSpec_aligned hI (h0 rfl), h⟩
  | n + 1, x, jr, c, b, d, pd, ppd, ob, rm, r0, rp, B, s, cxs, hI, hR, h, hxn, hy, _ => by
    have hx : x < b.width := by omega
    have key : ∀ (v : Bool) (d' : Dec) (s' : Spec.MQ.State) (cxs' : Spec.MQ.Contexts),
        Rel start d' s' cxs' →
        Out start
          (if n = 0 then
            (b.setByte y (x / 8)
              (((ob <<< 1) ||| (if v then 1 else 0)) <<< (7 - x % 8).toUInt32).toUInt8, d')
          else if jr = 7 then
            JBIG2.Refine.fastRow sh F ltp y ((y : Int) - dy) n (x + 1) 0 (c + 1)
              (if x % 8 = 7 then
                b.setByte y (x / 8) ((ob <<< 1) ||| (if v then 1 else 0)).toUInt8 else b) d'
              (if x % 8 = 7 then (pd <<< 1) ||| JBIG2.Generic.rowAbove
                (if x % 8 = 7 then
                  b.setByte y (x / 8) ((ob <<< 1) ||| (if v then 1 else 0)).toUInt8 else b)
                y 1 (x / 8 + 2) else pd <<< 1)
              ((ob <<< 1) ||| (if v then 1 else 0))
              ((rm <<< 1) ||| JBIG2.Refine.refByte F ((y : Int) - dy - 1) (c + 2))
              ((r0 <<< 1) ||| JBIG2.Refine.refByte F ((y : Int) - dy) (c + 2))
              ((rp <<< 1) ||| JBIG2.Refine.refByte F ((y : Int) - dy + 1) (c + 2))
          else
            JBIG2.Refine.fastRow sh F ltp y ((y : Int) - dy) n (x + 1) (jr + 1) c
              (if x % 8 = 7 then
                b.setByte y (x / 8) ((ob <<< 1) ||| (if v then 1 else 0)).toUInt8 else b) d'
              (if x % 8 = 7 then (pd <<< 1) ||| JBIG2.Generic.rowAbove
                (if x % 8 = 7 then
                  b.setByte y (x / 8) ((ob <<< 1) ||| (if v then 1 else 0)).toUInt8 else b)
                y 1 (x / 8 + 2) else pd <<< 1)
              ((ob <<< 1) ||| (if v then 1 else 0)) (rm <<< 1) (r0 <<< 1) (rp <<< 1))
          (Spec.Refine.pixelLoop offs F.toSpec dx dy ltp y n (x + 1) (B.set x y v) s' cxs') := by
      intro v d' s' cxs' hr
      by_cases hn : n = 0
      · subst hn
        rw [ite_eq_left rfl]
        exact ⟨toSpec_last hI (by omega) hy v, hr⟩
      · rw [ite_eq_right hn]
        have hR' : ∀ jr' c' rm' r0' rp', RefInv F dx ((y : Int) - dy) (x + 1) jr' c' rm' r0' rp' →
            ∀ (bb : JBIG2.Bitmap) (pp qq : UInt32), FastInv bb (B.set x y v) (x + 1) y pp qq
              ((ob <<< 1) ||| (if v then 1 else 0)) → bb.width = b.width → bb.height = b.height →
            Out start (JBIG2.Refine.fastRow sh F ltp y ((y : Int) - dy) n (x + 1) jr' c' bb d' pp
              ((ob <<< 1) ||| (if v then 1 else 0)) rm' r0' rp')
              (Spec.Refine.pixelLoop offs F.toSpec dx dy ltp y n (x + 1) (B.set x y v) s'
                cxs') := by
          intro jr' c' rm' r0' rp' hR2 bb pp qq hI2 hw hh
          exact fastRow_sim start hsh F dx dy ltp y n (x + 1) jr' c' bb d' pp qq _ rm' r0' rp'
            _ s' cxs' hI2 hR2 hr (by omega) (by omega) (fun h => absurd h hn)
        have hreg : ∀ jr' c' rm' r0' rp', RefInv F dx ((y : Int) - dy) (x + 1) jr' c' rm' r0' rp' →
            Out start (JBIG2.Refine.fastRow sh F ltp y ((y : Int) - dy) n (x + 1) jr' c'
              (if x % 8 = 7 then
                b.setByte y (x / 8) ((ob <<< 1) ||| (if v then 1 else 0)).toUInt8 else b) d'
              (if x % 8 = 7 then (pd <<< 1) ||| JBIG2.Generic.rowAbove
                (if x % 8 = 7 then
                  b.setByte y (x / 8) ((ob <<< 1) ||| (if v then 1 else 0)).toUInt8 else b)
                y 1 (x / 8 + 2) else pd <<< 1)
              ((ob <<< 1) ||| (if v then 1 else 0)) rm' r0' rp')
              (Spec.Refine.pixelLoop offs F.toSpec dx dy ltp y n (x + 1) (B.set x y v) s'
                cxs') := by
          intro jr' c' rm' r0' rp' hR2
          by_cases hj : x % 8 = 7
          · simp only [hj, ↓reduceIte]
            exact hR' _ _ _ _ _ hR2 _ _ _ (fastInv_load hI hx hy hj v) (by simp) (by simp)
          · simp only [hj, ↓reduceIte]
            exact hR' _ _ _ _ _ hR2 _ _ _ (fastInv_shift hI hx hy hj v) rfl rfl
        by_cases hr7 : jr = 7
        · rw [ite_eq_left hr7]
          exact hreg _ _ _ _ _ (refInv_load hR hr7)
        · rw [ite_eq_right hr7]
          exact hreg _ _ _ _ _ (refInv_shift hR hr7)
    have regs := regs_of hI hR
    unfold JBIG2.Refine.fastRow Spec.Refine.pixelLoop
    dsimp only
    rw [implicit_eq regs ltp]
    by_cases himp : (ltp && (JBIG2.Refine.window rm r0 rp == 0 ||
        JBIG2.Refine.window rm r0 rp == 0x1FF)) = true
    · simp only [himp, ↓reduceIte]
      exact key _ d s cxs h
    · simp only [himp, ↓reduceIte, Bool.false_eq_true]
      rw [context_eq hsh regs]
      obtain ⟨e1, e2⟩ := step_sim h (Spec.Refine.contextOf B F.toSpec dx dy x y offs)
      generalize Spec.MQ.decode s cxs (Spec.Refine.contextOf B F.toSpec dx dy x y offs) = D
        at e1 e2
      obtain ⟨v, s', c'⟩ := D
      simp only at e1 e2 ⊢
      rw [← e1]
      exact key _ _ _ _ e2


/-- **`rowLoop` = spec `rowLoop`.** SLTP in the same context, `LTP` toggled the same way, then
the fast path (`fastRow_sim`, from `fastInv_start` and `refInv_start`) when `shapeOf` found a
shape, the general path (`generalRow_sim`) otherwise. -/
theorem rowLoop_sim (start : Nat) (t : Spec.Refine.Template) (offs : Spec.Refine.Offsets)
    (F : JBIG2.Bitmap) (dx dy : Int) (tpgron : Bool) (w : Nat) (shO : Option Shape)
    (hsh : shO = shapeOf offs) :
    ∀ (n y : Nat) (ltp : Bool) (b : JBIG2.Bitmap) (d : Dec) (s : Spec.MQ.State)
      (cxs : Spec.MQ.Contexts), Rel start d s cxs → b.width = w → y + n = b.height →
      Out start (JBIG2.Refine.rowLoop t.sltpContext offs shO F dx dy tpgron w n y ltp b d)
        (Spec.Refine.rowLoop t offs F.toSpec dx dy tpgron w n y ltp b.toSpec s cxs)
  | 0, _, _, _, _, _, _, h, _, _ => ⟨rfl, h⟩
  | n + 1, y, ltp, b, d, s, cxs, h, hw, hy => by
    unfold JBIG2.Refine.rowLoop Spec.Refine.rowLoop
    dsimp only
    have hL : (if tpgron then Bool.xor ltp (if tpgron then d.step t.sltpContext else d).bit
          else ltp) = (Spec.Refine.ltpStep t tpgron ltp s cxs).1 ∧
        Rel start (if tpgron then d.step t.sltpContext else d)
          (Spec.Refine.ltpStep t tpgron ltp s cxs).2.1
          (Spec.Refine.ltpStep t tpgron ltp s cxs).2.2 := by
      cases tpgron
      · exact ⟨rfl, h⟩
      · obtain ⟨e1, e2⟩ := step_sim h t.sltpContext
        simp only [↓reduceIte, Spec.Refine.ltpStep]
        exact ⟨by rw [e1], e2⟩
    obtain ⟨hl, hr⟩ := hL
    generalize Spec.Refine.ltpStep t tpgron ltp s cxs = L at hl hr ⊢
    obtain ⟨l, s1, c1⟩ := L
    generalize (if tpgron then d.step t.sltpContext else d) = d1 at hl hr ⊢
    simp only at hl hr ⊢
    rw [hl]
    have hd := Spec.Refine.pixelLoop_dims offs F.toSpec dx dy l y w 0 b.toSpec s1 c1
    cases shO with
    | some sh =>
      have hf := fastRow_sim start hsh.symm F dx dy l y w 0 _ _ b d1 _ _ 0 _ _ _ b.toSpec s1 c1
        (fastInv_start b y) (refInv_start F dx ((y : Int) - dy)) hr (by omega) (by omega)
        (fun _ => rfl)
      generalize Spec.Refine.pixelLoop offs F.toSpec dx dy l y w 0 b.toSpec s1 c1 = R at hf hd ⊢
      obtain ⟨B', s', c'⟩ := R
      obtain ⟨hb', hr'⟩ := hf
      simp only at hb' hr' hd ⊢
      rw [← hb'] at hd ⊢
      simp only [JBIG2.Bitmap.toSpec_width, JBIG2.Bitmap.toSpec_height] at hd
      exact rowLoop_sim start t offs F dx dy tpgron w (some sh) hsh n (y + 1) l _ _ s' c' hr'
        (by omega) (by omega)
    | none =>
      have hf := generalRow_sim start offs F dx dy l y w 0 b d1 s1 c1 hr
      generalize JBIG2.Refine.generalRow offs F dx dy l y w 0 b d1 = r at hf ⊢
      generalize Spec.Refine.pixelLoop offs F.toSpec dx dy l y w 0 b.toSpec s1 c1 = R at hf hd ⊢
      obtain ⟨b', d'⟩ := r
      obtain ⟨B', s', c'⟩ := R
      obtain ⟨hb', hr'⟩ := hf
      simp only at hb' hr' hd ⊢
      subst hb'
      simp only [JBIG2.Bitmap.toSpec_width, JBIG2.Bitmap.toSpec_height] at hd
      exact rowLoop_sim start t offs F dx dy tpgron w none hsh n (y + 1) l b' d' s' c' hr'
        (by omega) (by omega)

/-- **C8, first half, relational form.** From MQ decoders related as in C2, the fast
refinement decoder and the specification both fail (validation) or both succeed, with the
fast bitmap abstracting to the spec's and the final decoders related. Every parameter set:
both templates, every admissible A1 and every A2 (fast path at the nominal ones, general path
elsewhere), TPGRON on or off, any DX/DY (negative included), any reference, any size. -/
theorem c8_refine_fast_rel {start : Nat} (p : JBIG2.Refine.Params) {d : Dec}
    {s : Spec.MQ.State} {cxs : Spec.MQ.Contexts} (h : Rel start d s cxs) :
    Option.Rel (Out start) (JBIG2.Refine.decode p d) (Spec.Refine.decode p.toSpec s cxs) := by
  unfold JBIG2.Refine.decode Spec.Refine.decode
  rw [JBIG2.Refine.validate_toSpec]
  cases JBIG2.Refine.validate p with
  | none => exact .none
  | some v =>
    obtain ⟨t, offs⟩ := v
    refine .some ?_
    have e : Spec.Bitmap.new p.toSpec.width p.toSpec.height false =
        (JBIG2.Bitmap.alloc p.width p.height false).toSpec :=
      (JBIG2.Bitmap.toSpec_alloc _ _ _).symm
    rw [e]
    exact rowLoop_sim start t offs p.reference p.refDX p.refDY p.tpgron p.width _ rfl p.height 0
      false _ d s cxs h rfl (by simp)

/-- **C8, first half.** The fast decoder's bitmap, abstracted, is the specification's (as
`Option`s), from related MQ decoders. -/
theorem c8_refine_fast_eq {start : Nat} (p : JBIG2.Refine.Params) {d : Dec}
    {s : Spec.MQ.State} {cxs : Spec.MQ.Contexts} (h : Rel start d s cxs) :
    (JBIG2.Refine.decode p d).map (fun r => r.1.toSpec) =
      (Spec.Refine.decode p.toSpec s cxs).map (·.1) := by
  have hr := c8_refine_fast_rel p h
  generalize JBIG2.Refine.decode p d = A at hr ⊢
  generalize Spec.Refine.decode p.toSpec s cxs = B at hr ⊢
  cases hr with
  | none => rfl
  | some hr => simp only [Option.map_some, hr.1]

/-- C8 for a successful fast decode: the spec returns the abstracted bitmap and a related MQ
state and contexts (text regions and symbol dictionaries continue on both sides). -/
theorem c8_refine_fast_some {start : Nat} {p : JBIG2.Refine.Params} {d : Dec}
    {s : Spec.MQ.State} {cxs : Spec.MQ.Contexts} (h : Rel start d s cxs) {b : JBIG2.Bitmap}
    {d' : Dec} (hd : JBIG2.Refine.decode p d = some (b, d')) :
    ∃ s' cxs', Spec.Refine.decode p.toSpec s cxs = some (b.toSpec, s', cxs') ∧
      Rel start d' s' cxs' := by
  have hr := c8_refine_fast_rel p h
  rw [hd] at hr
  generalize Spec.Refine.decode p.toSpec s cxs = B at hr ⊢
  cases hr with
  | some hr =>
    rename_i R
    exact ⟨R.2.1, R.2.2, by rw [hr.1], hr.2⟩

/-- The number of contexts agrees with the spec's. -/
theorem contextCount_toSpec (p : JBIG2.Refine.Params) :
    JBIG2.Refine.contextCount p = Spec.Refine.contextCount p.toSpec := rfl

/-- **C8 at the segment level.** A successful `decodeRegion` returns the bitmap the
specification decodes from the region's coded bytes `[r.pos, r.stop)` with fresh contexts
(`Spec.Refine.decodeFresh`), and a decoder related to the spec's final state. -/
theorem c8_decodeRegion (L : Limits) (hdr : RefineRegionHeader) (reference : JBIG2.Bitmap)
    (dx dy : Int) (r : JBIG2.Reader) {b : JBIG2.Bitmap} {d' : Dec}
    (h : JBIG2.Refine.decodeRegion L hdr reference dx dy r = .ok (b, d')) :
    Spec.Refine.decodeFresh (JBIG2.Refine.Params.ofHeader hdr reference dx dy).toSpec
        (JBIG2.Spec.MQEquiv.segment r.data r.pos r.stop) = some b.toSpec ∧
      ∃ s' cxs', Rel r.pos d' s' cxs' := by
  have hd : JBIG2.Refine.decode (JBIG2.Refine.Params.ofHeader hdr reference dx dy)
      (Dec.ofReader r (JBIG2.MQ.freshContexts
        (JBIG2.Refine.contextCount (JBIG2.Refine.Params.ofHeader hdr reference dx dy)))) =
        some (b, d') := by
    unfold JBIG2.Refine.decodeRegion at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases h; assumption
  have hrel := JBIG2.Spec.MQEquiv.init_sim r.data r.pos r.stop _ _
    (JBIG2.Spec.MQEquiv.freshContexts_rel
      (JBIG2.Refine.contextCount (JBIG2.Refine.Params.ofHeader hdr reference dx dy)))
  obtain ⟨s', c', hs, hr⟩ := c8_refine_fast_some hrel hd
  refine ⟨?_, s', c', hr⟩
  unfold Spec.Refine.decodeFresh
  rw [← contextCount_toSpec, hs]
  rfl

/-- **Rule 5 at the segment level.** With the size within `Limits`, `decodeRegion` succeeds
whenever the specification decodes the region's coded bytes: no stream the spec accepts is
refused. -/
theorem c8_decodeRegion_complete (L : Limits) (hdr : RefineRegionHeader)
    (reference : JBIG2.Bitmap) (dx dy : Int) (r : JBIG2.Reader)
    (hc : checkBitmapSize L hdr.region.width hdr.region.height .refine r.pos = .ok ())
    (hs : (Spec.Refine.decodeFresh (JBIG2.Refine.Params.ofHeader hdr reference dx dy).toSpec
        (JBIG2.Spec.MQEquiv.segment r.data r.pos r.stop)).isSome) :
    ∃ b d', JBIG2.Refine.decodeRegion L hdr reference dx dy r = .ok (b, d') := by
  have hrel := JBIG2.Spec.MQEquiv.init_sim r.data r.pos r.stop _ _
    (JBIG2.Spec.MQEquiv.freshContexts_rel
      (JBIG2.Refine.contextCount (JBIG2.Refine.Params.ofHeader hdr reference dx dy)))
  have hR := c8_refine_fast_rel (JBIG2.Refine.Params.ofHeader hdr reference dx dy) hrel
  unfold Spec.Refine.decodeFresh at hs
  rw [← contextCount_toSpec] at hs
  generalize Spec.Refine.decode _ _ _ = B at hR hs
  unfold JBIG2.Refine.decodeRegion
  simp only [bind, Except.bind, pure, Except.pure]
  have hc' : checkBitmapSize L (JBIG2.Refine.Params.ofHeader hdr reference dx dy).width
      (JBIG2.Refine.Params.ofHeader hdr reference dx dy).height .refine r.pos = .ok () := hc
  rw [hc']
  dsimp only
  have hR' : Option.Rel (Out r.pos) (JBIG2.Refine.decode
      (JBIG2.Refine.Params.ofHeader hdr reference dx dy)
      (Dec.ofReader r (JBIG2.MQ.freshContexts
        (JBIG2.Refine.contextCount (JBIG2.Refine.Params.ofHeader hdr reference dx dy))))) B := hR
  generalize JBIG2.Refine.decode (JBIG2.Refine.Params.ofHeader hdr reference dx dy)
      (Dec.ofReader r (JBIG2.MQ.freshContexts
        (JBIG2.Refine.contextCount (JBIG2.Refine.Params.ofHeader hdr reference dx dy)))) = A
    at hR' ⊢
  cases hR' with
  | none => simp at hs
  | @some a _ _ => exact ⟨a.1, a.2, rfl⟩

end JBIG2.Spec.RefineEquiv
