import JBIG2.Combine
import JBIG2Spec.Bitmap

/-!
# C5: byte-level combination equals the per-pixel definition (Plan.md §4 C5, §6 item 6; T.88 8.2)

**Specification.** `Spec.Bitmap.combine dst src x y op` is the per-pixel definition of
combining a source bitmap placed with its top-left pixel at the signed position `(x, y)` of a
destination with operator `op` (T.88 8.2, operators as `CombOp.apply`): the result has the
destination's size, and its pixel `(i, j)` is `op.apply (dst i j) (src (i - x) (j - y))` when
`(i - x, j - y)` lies inside `src` (`Covers`), and `dst i j` otherwise.

**Theorems.**

* `c5_combine` (C5): `(dst.combine src x y op).toSpec = Spec.Bitmap.combine dst.toSpec
  src.toSpec x y op` for all bitmaps, all `Int` offsets and all five operators — no side
  condition.
* `c5_frame`: every destination pixel not covered by the source is unchanged (the "changes
  nothing outside" half of C5; `width_combine`/`height_combine`: the size is unchanged).
  `Spec.Bitmap.get_combine_of_not_covers` is the same statement for the spec.

**Proof structure.** Per byte: `bitAt_alignByte` (bits of the 16-bit shifted window),
`bitAt_combineByte` (bytewise operator = `CombOp.apply` per bit), `bitAt_mergeByte`,
`bitAt_colMask` (the mask selects exactly the columns in `[lo, hi)`), combined into
`bitAt_alignRow` (the aligned byte's bit `k` is source pixel `8c + k - x`, via
`bitAt_rowByte`). Per row: `get_combineRow` by induction on the byte count with
`get_setByte`; per bitmap: `get_combineRows` by induction on the row count; then
`get_combine` (the clipping arithmetic, by `omega` on `Int`/`Nat` with `min`/`max`/`toNat`)
and `Spec.Bitmap.ext`.
-/

namespace JBIG2

namespace Spec.Bitmap

/-- The source pixel `(i - x, j - y)` of destination pixel `(i, j)` lies inside a source of
size `w × h` placed with its top-left pixel at `(x, y)`. -/
def Covers (w h : Nat) (x y : Int) (i j : Nat) : Prop :=
  0 ≤ (i : Int) - x ∧ (i : Int) - x < w ∧ 0 ≤ (j : Int) - y ∧ (j : Int) - y < h

/-- `Covers` is decidable. -/
instance (w h : Nat) (x y : Int) (i j : Nat) : Decidable (Covers w h x y i j) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The per-pixel definition of combination (T.88 8.2): `src` placed with its top-left pixel
at the signed position `(x, y)` of `dst`; destination pixel `(i, j)` becomes
`op.apply (dst i j) (src (i - x) (j - y))` when the source covers it and stays `dst i j`
otherwise; the destination size is unchanged. -/
def combine (dst src : Bitmap) (x y : Int) (op : CombOp) : Bitmap :=
  ofFn dst.width dst.height fun i j =>
    if Covers src.width src.height x y i j then
      op.apply (dst.get i j) (src.getI ((i : Int) - x) ((j : Int) - y))
    else dst.get i j

/-- The spec combination keeps the destination width. -/
@[simp] theorem width_combine (dst src : Bitmap) (x y : Int) (op : CombOp) :
    (combine dst src x y op).width = dst.width := rfl

/-- The spec combination keeps the destination height. -/
@[simp] theorem height_combine (dst src : Bitmap) (x y : Int) (op : CombOp) :
    (combine dst src x y op).height = dst.height := rfl

/-- The spec combination changes no pixel that the source does not cover. -/
theorem get_combine_of_not_covers (dst src : Bitmap) (x y : Int) (op : CombOp) (i j : Nat)
    (h : ¬ Covers src.width src.height x y i j) :
    (combine dst src x y op).get i j = dst.get i j := by
  unfold combine
  rw [get_ofFn, ite_eq_right h]
  by_cases hin : i < dst.width ∧ j < dst.height
  · rw [decide_eq_true hin, Bool.true_and]
  · rw [decide_eq_false hin, Bool.false_and, get_eq_false hin]

end Spec.Bitmap

namespace Bitmap

/-! ### Bytes -/

/-- Bits of an exclusive or of bytes. -/
theorem bitAt_xor (a b : UInt8) {k : Nat} (hk : k < 8) :
    bitAt (a ^^^ b) k = (bitAt a k ^^ bitAt b k) := by
  rw [bitAt_eq _ hk, bitAt_eq _ hk, bitAt_eq _ hk, UInt8.toNat_xor, Nat.testBit_xor]

/-- The bytewise operator is `CombOp.apply` on every bit. -/
theorem bitAt_combineByte (op : CombOp) (d s : UInt8) {k : Nat} (hk : k < 8) :
    bitAt (op.combineByte d s) k = op.apply (bitAt d k) (bitAt s k) := by
  cases op <;> simp only [CombOp.combineByte, CombOp.apply, bitAt_or _ _ hk, bitAt_and _ _ hk,
    bitAt_xor _ _ hk, bitAt_ff hk, Bool.xor_true]

/-- `mergeByte old new mask` takes the bits of `new` where `mask` is set and of `old`
elsewhere. -/
theorem bitAt_mergeByte (o n m : UInt8) {k : Nat} (hk : k < 8) :
    bitAt (mergeByte o n m) k = if bitAt m k then bitAt n k else bitAt o k := by
  unfold mergeByte
  rw [bitAt_xor _ _ hk, bitAt_and _ _ hk, bitAt_xor _ _ hk]
  cases bitAt o k <;> cases bitAt n k <;> cases bitAt m k <;> rfl

/-- `colMask lo hi c` selects exactly the bits of byte `c` whose columns lie in `[lo, hi)`. -/
theorem bitAt_colMask (lo hi c : Nat) {k : Nat} (hk : k < 8) :
    bitAt (colMask lo hi c) k = decide (lo ≤ 8 * c + k ∧ 8 * c + k < hi) := by
  unfold colMask
  rw [bitAt_and _ _ hk, bitAt_xor _ _ hk, bitAt_headMask (Nat.min_le_right _ _) hk,
    bitAt_headMask (Nat.min_le_right _ _) hk, bitAt_ff hk]
  generalize hA : decide (k < min (hi - 8 * c) 8) = A
  generalize hB : decide (k < min (lo - 8 * c) 8) = B
  cases A <;> cases B <;> simp at hA hB ⊢ <;> omega

/-- Bit `k` of `alignByte hi lo r` is bit `r + k` of the 16-bit word `hi : lo`. -/
theorem bitAt_alignByte (hi lo : UInt8) {r k : Nat} (hr : r < 8) (hk : k < 8) :
    bitAt (alignByte hi lo r) k = if r + k < 8 then bitAt hi (r + k) else bitAt lo (r + k - 8) := by
  have hw : (hi.toUInt16 * 256 + lo.toUInt16).toNat = 2 ^ 8 * hi.toNat + lo.toNat := by
    have := hi.toNat_lt; have := lo.toNat_lt
    simp only [UInt16.toNat_add, UInt16.toNat_mul, UInt8.toNat_toUInt16]
    simp; omega
  have hs : ((8 - r).toUInt16).toNat % 16 = 8 - r := by
    simp only [Nat.toUInt16, UInt16.toNat_ofNat']; omega
  unfold alignByte
  rw [bitAt_eq _ hk, UInt16.toNat_toUInt8, UInt16.toNat_shiftRight, hs, hw,
    Nat.testBit_mod_two_pow, Nat.shiftRight_eq_div_pow,
    Nat.testBit_div_two_pow, Nat.testBit_two_pow_mul_add _ lo.toNat_lt]
  rw [decide_eq_true (by omega : 7 - k < 8), Bool.true_and]
  by_cases h : r + k < 8
  · rw [ite_eq_left h, bitAt_eq _ (by omega), ite_eq_right (by omega)]; congr 1; omega
  · rw [ite_eq_right h, bitAt_eq _ (by omega), ite_eq_left (by omega)]; congr 1; omega


/-- The aligned source byte for destination byte `c` holds, at bit `k`, the source pixel
`8c + k - x` of row `sy`, whenever that column lies inside the source. -/
theorem bitAt_alignRow (src : Bitmap) (sy r c p : Nat) (x : Int) {k : Nat} (hr : r < 8)
    (hk : k < 8) (hp : (8 * p : Int) = 8 * c - x - r + 8) (h0 : x ≤ 8 * c + k)
    (h1 : (8 * c + k : Int) < x + src.width) :
    bitAt (alignByte (src.rowByte sy (p - 1)) (src.rowByte sy p) r) k =
      src.get (8 * c + k - x).toNat sy := by
  rw [bitAt_alignByte _ _ hr hk]
  by_cases h : r + k < 8
  · rw [ite_eq_left h, bitAt_rowByte _ _ _ h (by omega)]
    congr 1; omega
  · rw [ite_eq_right h, bitAt_rowByte _ _ _ (by omega) (by omega)]
    congr 1; omega

/-- The pixels after the row loop: the pixels of row `yy` in bytes `c … c + n - 1` and
columns `[lo, hi)` are combined with source row `sy`; every other pixel is unchanged. -/
theorem get_combineRow (op : CombOp) (src : Bitmap) (sy lo hi r yy : Nat) (x : Int)
    (hr : r < 8) (hlo : x ≤ lo) (hhi : (hi : Int) ≤ x + src.width) :
    ∀ (n : Nat) (b : Bitmap) (c p : Nat), hi ≤ b.width → yy < b.height →
      (8 * p : Int) = 8 * c - x - r + 8 → ∀ i j,
      (combineRow op src sy lo hi r yy b c p n).get i j =
        if j = yy ∧ c ≤ i / 8 ∧ i / 8 < c + n ∧ lo ≤ i ∧ i < hi then
          op.apply (b.get i j) (src.get (i - x).toNat sy)
        else b.get i j := by
  intro n
  induction n with
  | zero =>
    intro b c p _ _ _ i j
    rw [ite_eq_right (by omega)]
    rfl
  | succ n ih =>
    intro b c p hw hh hp i j
    simp only [combineRow]
    rw [ih _ _ _ (by rw [width_setByte]; exact hw) (by rw [height_setByte]; exact hh)
      (by push_cast; omega)]
    by_cases hc : j = yy ∧ i / 8 = c ∧ i < b.width
    · obtain ⟨rfl, hc, hiw⟩ := hc
      have hk : i % 8 < 8 := Nat.mod_lt _ (by omega)
      have hi8 : 8 * c + i % 8 = i := by omega
      rw [ite_eq_right (fun h => by omega), get_setByte, ite_eq_left ⟨rfl, hc, hiw, hh⟩,
        bitAt_mergeByte _ _ _ hk, bitAt_colMask _ _ _ hk, hi8]
      by_cases hm : lo ≤ i ∧ i < hi
      · rw [decide_eq_true hm, ite_eq_left rfl, ite_eq_left ⟨rfl, by omega, by omega, hm.1, hm.2⟩,
          bitAt_combineByte _ _ _ hk, bitAt_rowByte _ _ _ hk (by omega), hi8,
          bitAt_alignRow _ _ _ _ _ _ hr hk hp (by omega) (by omega),
          show (8 * (c : Int) + ((i % 8 : Nat) : Int) - x) = (i : Int) - x by omega]
      · rw [decide_eq_false hm]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ite_eq_right (fun h => hm ⟨h.2.2.2.1, h.2.2.2.2⟩), bitAt_rowByte _ _ _ hk (by omega),
          hi8]
    · have e : (b.setByte yy c (mergeByte (b.rowByte yy c)
          (op.combineByte (b.rowByte yy c) (alignByte (src.rowByte sy (p - 1))
            (src.rowByte sy p) r)) (colMask lo hi c))).get i j = b.get i j := by
        rw [get_setByte, ite_eq_right (fun h => hc ⟨h.1, h.2.1, h.2.2.1⟩)]
      rw [e]
      by_cases hd : j = yy ∧ c ≤ i / 8 ∧ i / 8 < c + (n + 1) ∧ lo ≤ i ∧ i < hi
      · rw [ite_eq_left hd, ite_eq_left ⟨hd.1, by omega, by omega, hd.2.2.2⟩]
      · rw [ite_eq_right hd, ite_eq_right (fun h => hd ⟨h.1, by omega, by omega, h.2.2.2⟩)]

/-! ### Loops -/

/-- The row loop keeps the width. -/
theorem width_combineRow (op : CombOp) (src : Bitmap) (sy lo hi r yy : Nat) :
    ∀ (n : Nat) (b : Bitmap) (c p : Nat), (combineRow op src sy lo hi r yy b c p n).width = b.width
  | 0, _, _, _ => rfl
  | n + 1, b, c, p => by
    simp only [combineRow]; rw [width_combineRow op src sy lo hi r yy n, width_setByte]

/-- The row loop keeps the height. -/
theorem height_combineRow (op : CombOp) (src : Bitmap) (sy lo hi r yy : Nat) :
    ∀ (n : Nat) (b : Bitmap) (c p : Nat),
      (combineRow op src sy lo hi r yy b c p n).height = b.height
  | 0, _, _, _ => rfl
  | n + 1, b, c, p => by
    simp only [combineRow]; rw [height_combineRow op src sy lo hi r yy n, height_setByte]

/-- The rows loop keeps the width. -/
theorem width_combineRows (op : CombOp) (src : Bitmap) (lo hi r c0 p0 nc : Nat) :
    ∀ (n : Nat) (b : Bitmap) (yy sy : Nat),
      (combineRows op src lo hi r c0 p0 nc b yy sy n).width = b.width
  | 0, _, _, _ => rfl
  | n + 1, b, yy, sy => by
    simp only [combineRows]; rw [width_combineRows op src lo hi r c0 p0 nc n, width_combineRow]

/-- The rows loop keeps the height. -/
theorem height_combineRows (op : CombOp) (src : Bitmap) (lo hi r c0 p0 nc : Nat) :
    ∀ (n : Nat) (b : Bitmap) (yy sy : Nat),
      (combineRows op src lo hi r c0 p0 nc b yy sy n).height = b.height
  | 0, _, _, _ => rfl
  | n + 1, b, yy, sy => by
    simp only [combineRows]; rw [height_combineRows op src lo hi r c0 p0 nc n, height_combineRow]

/-- The pixels after the rows loop: rows `yy … yy + n - 1`, columns `[lo, hi)` are combined
with source rows `sy …`; every other pixel is unchanged. -/
theorem get_combineRows (op : CombOp) (src : Bitmap) (lo hi r c0 p0 nc : Nat) (x : Int)
    (hr : r < 8) (hlo : x ≤ lo) (hhi : (hi : Int) ≤ x + src.width)
    (hp : (8 * p0 : Int) = 8 * c0 - x - r + 8)
    (hcols : ∀ i, lo ≤ i → i < hi → c0 ≤ i / 8 ∧ i / 8 < c0 + nc) :
    ∀ (n : Nat) (b : Bitmap) (yy sy : Nat), hi ≤ b.width → yy + n ≤ b.height → ∀ i j,
      (combineRows op src lo hi r c0 p0 nc b yy sy n).get i j =
        if yy ≤ j ∧ j < yy + n ∧ lo ≤ i ∧ i < hi then
          op.apply (b.get i j) (src.get (i - x).toNat (sy + (j - yy)))
        else b.get i j := by
  intro n
  induction n with
  | zero =>
    intro b yy sy _ _ i j
    rw [ite_eq_right (by omega)]
    rfl
  | succ n ih =>
    intro b yy sy hw hh i j
    simp only [combineRows]
    rw [ih _ _ _ (by rw [width_combineRow]; exact hw) (by rw [height_combineRow]; omega),
      get_combineRow op src sy lo hi r yy x hr hlo hhi nc b c0 p0 hw (by omega) hp]
    by_cases hj : j = yy
    · subst hj
      rw [ite_eq_right (by omega)]
      by_cases hm : lo ≤ i ∧ i < hi
      · have := hcols i hm.1 hm.2
        rw [ite_eq_left ⟨rfl, this.1, this.2, hm⟩, ite_eq_left ⟨by omega, by omega, hm⟩,
          Nat.sub_self, Nat.add_zero]
      · rw [ite_eq_right (fun h => hm h.2.2.2), ite_eq_right (fun h => hm h.2.2)]
    · simp only [hj, false_and, ↓reduceIte]
      by_cases hd : yy ≤ j ∧ j < yy + (n + 1) ∧ lo ≤ i ∧ i < hi
      · rw [ite_eq_left ⟨by omega, by omega, hd.2.2⟩, ite_eq_left hd]
        congr 2; omega
      · rw [ite_eq_right (fun h => hd ⟨by omega, by omega, h.2.2⟩), ite_eq_right hd]

/-! ### Bitmaps -/

/-- `combine` keeps the width of the destination. -/
@[simp] theorem width_combine (dst src : Bitmap) (x y : Int) (op : CombOp) :
    (dst.combine src x y op).width = dst.width := by
  rw [combine_eq]; dsimp only; split
  · rw [width_combineRows]
  · rfl

/-- `combine` keeps the height of the destination. -/
@[simp] theorem height_combine (dst src : Bitmap) (x y : Int) (op : CombOp) :
    (dst.combine src x y op).height = dst.height := by
  rw [combine_eq]; dsimp only; split
  · rw [height_combineRows]
  · rfl

/-- The pixels of `combine`: a destination pixel `(i, j)` whose source pixel `(i - x, j - y)`
lies inside `src` is combined with it by `op`; every other pixel is unchanged. -/
theorem get_combine (dst src : Bitmap) (x y : Int) (op : CombOp) (i j : Nat) :
    (dst.combine src x y op).get i j =
      if (x ≤ i ∧ (i : Int) < x + src.width ∧ y ≤ j ∧ (j : Int) < y + src.height) ∧
          i < dst.width ∧ j < dst.height then
        op.apply (dst.get i j) (src.get (i - x).toNat (j - y).toNat)
      else dst.get i j := by
  rw [combine_eq]; dsimp only
  split
  · rename_i hov
    rw [get_combineRows op src _ _ _ _ _ _ x (by omega) (by omega) (by omega) (by omega)
      (fun i h1 h2 => ⟨Nat.div_le_div_right h1, by omega⟩) _ dst _ _ (by omega) (by omega)]
    by_cases hc : (x ≤ i ∧ (i : Int) < x + src.width ∧ y ≤ j ∧ (j : Int) < y + src.height) ∧
        i < dst.width ∧ j < dst.height
    · rw [ite_eq_left (by omega), ite_eq_left hc]
      congr 2; omega
    · rw [ite_eq_right (by omega), ite_eq_right hc]
  · rename_i hov
    rw [ite_eq_right (by omega)]

/-- **C5** (Plan.md §4): the byte-level combination `Bitmap.combine` equals the per-pixel
definition of T.88 8.2 (`Spec.Bitmap.combine`) for every destination, every source, every
signed offset (huge, negative, far outside) and every operator. -/
theorem c5_combine (dst src : Bitmap) (x y : Int) (op : CombOp) :
    (dst.combine src x y op).toSpec = Spec.Bitmap.combine dst.toSpec src.toSpec x y op := by
  apply Spec.Bitmap.ext (toSpec_wf _) (Spec.Bitmap.wf_ofFn _ _ _) (by rw [toSpec_width, width_combine]; rfl)
    (by rw [toSpec_height, height_combine]; rfl)
  intro i j hi hj
  simp only [toSpec_width, width_combine, toSpec_height, height_combine] at hi hj
  rw [toSpec_get, get_combine, Spec.Bitmap.get_ofFn, toSpec_width,
    toSpec_height, decide_eq_true ⟨hi, hj⟩, Bool.true_and, toSpec_width, toSpec_height,
    toSpec_get, toSpec_getI, getI_eq]
  by_cases hc : Spec.Bitmap.Covers src.width src.height x y i j
  · unfold Spec.Bitmap.Covers at hc
    rw [ite_eq_left ⟨⟨by omega, by omega, by omega, by omega⟩, hi, hj⟩,
      ite_eq_left (by unfold Spec.Bitmap.Covers; omega), ite_eq_left ⟨hc.1, hc.2.2.1⟩]
  · unfold Spec.Bitmap.Covers at hc
    rw [ite_eq_right (fun h => hc (by omega)),
      ite_eq_right (by unfold Spec.Bitmap.Covers; omega)]

/-- C5, frame part: combination changes no destination pixel outside the area the source
covers. -/
theorem c5_frame (dst src : Bitmap) (x y : Int) (op : CombOp) (i j : Nat)
    (h : ¬ Spec.Bitmap.Covers src.width src.height x y i j) :
    (dst.combine src x y op).get i j = dst.get i j := by
  unfold Spec.Bitmap.Covers at h
  rw [get_combine, ite_eq_right (fun h' => h (by omega))]

end Bitmap

end JBIG2
