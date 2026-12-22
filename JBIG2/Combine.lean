import JBIG2.Bitmap

/-!
# Byte-level combination of bitmaps (Plan.md §4 C5, §6 item 6; T.88 8.2, 6.2)

`Bitmap.combine dst src x y op` combines the source bitmap `src`, placed with its top-left
pixel at the **signed** destination position `(x, y)`, into `dst` with the combination
operator `op` (T.88 8.2: OR, AND, XOR, XNOR, REPLACE): every destination pixel `(i, j)`
whose source pixel `(i - x, j - y)` lies inside `src` becomes `op (dst i j) (src (i-x) (j-y))`;
every other pixel is unchanged and the size of `dst` is unchanged. This is the blit of page
make-up (placing regions, clause 8), text regions (placing symbols, 6.4.5) and halftone
regions (placing patterns, 6.6.5).

**Algorithm.** The overlap is clipped once in `Int` (coordinates may be huge or negative —
no wrap; an empty overlap returns `dst` unchanged): destination columns `[lo, hi)` and rows
`[y0, y1)`. Then for each destination row and each destination byte `c` meeting `[lo, hi)`:

* the eight source pixels aligned with destination byte `c` are read as one byte
  (`alignByte`): two raw source bytes `p - 1`, `p` glued into a 16-bit word and shifted by
  the constant bit offset `r = (-x) mod 8` (`p` advances by one per destination byte);
* the operator is applied to whole bytes (`CombOp.combineByte`: `|||`, `&&&`, `^^^`,
  XNOR as `^^^ ^^^ 0xFF`, REPLACE the source);
* only the bits of byte `c` inside `[lo, hi)` change (`colMask`, built from `headMask`;
  `mergeByte old new mask = old ^^^ ((old ^^^ new) &&& mask)`), and the byte is written back
  in place on a uniquely owned destination.

`combineRow` and `combineRows` describe these steps with `rowByte` and `setByte`.
The production loop hoists both strides and edge masks, carries one source
byte between iterations, and works directly on the byte arrays. `combine_eq`
proves that both loops produce exactly the same bitmap.

Source bits outside the source (padding bits, the byte before column 0) only ever land
under a cleared mask bit, so raw `rowByte` reads suffice. Destination padding bits may
change (they are don't-care, `JBIG2/Bitmap.lean`). Loops are structurally recursive on a
row count and a byte count. The wide loop uses `USize` cursors after a range check,
with `UInt8`/`UInt16` arithmetic on the pixel data.

C5 (`JBIG2Spec/CombineEquiv.lean`, `c5_combine`): `(dst.combine src x y op).toSpec` equals
the per-pixel definition `Spec.Bitmap.combine`, for all inputs.

**Source caveat.** No text of T.88 has been read in this project (`docs/standard.md` §1);
operator semantics as in `JBIG2Spec/Bitmap.lean` (`CombOp.apply`, after jbig2dec
`jbig2_image_compose`).
-/

namespace JBIG2

/-- A combination operator applied bitwise to two bytes of eight pixels each: destination
byte `d`, source byte `s` (each bit as `CombOp.apply`). -/
@[inline] def CombOp.combineByte (op : CombOp) (d s : UInt8) : UInt8 :=
  match op with
  | .or => d ||| s
  | .and => d &&& s
  | .xor => d ^^^ s
  | .xnor => d ^^^ s ^^^ 0xFF
  | .replace => s

namespace Bitmap

/-- The byte made of bits `r … r + 7` (MSB first) of the 16-bit word `hi : lo`, for
`r < 8` (for `r = 0` it is `hi`). -/
@[inline] def alignByte (hi lo : UInt8) (r : Nat) : UInt8 :=
  ((hi.toUInt16 * 256 + lo.toUInt16) >>> (8 - r).toUInt16).toUInt8

/-- `old` with the bits selected by `mask` replaced by the bits of `new`. -/
@[inline] def mergeByte (old new mask : UInt8) : UInt8 :=
  old ^^^ ((old ^^^ new) &&& mask)

/-- The mask of the bits of destination byte `c` whose columns lie in `[lo, hi)`. -/
@[inline] def colMask (lo hi c : Nat) : UInt8 :=
  headMask (min (hi - 8 * c) 8) &&& (headMask (min (lo - 8 * c) 8) ^^^ 0xFF)

/-- The row loop of `combine`: combines `n` destination bytes `c, c+1, …` of row `yy` of `b`
with the source row `sy`, source byte index `p` aligned with destination byte `c` (see the
module doc), bit offset `r`, columns clipped to `[lo, hi)`. -/
def combineRow (op : CombOp) (src : Bitmap) (sy lo hi r yy : Nat) :
    Bitmap → Nat → Nat → Nat → Bitmap
  | b, _, _, 0 => b
  | b, c, p, n + 1 =>
    let a := alignByte (src.rowByte sy (p - 1)) (src.rowByte sy p) r
    let v := mergeByte (b.rowByte yy c) (op.combineByte (b.rowByte yy c) a) (colMask lo hi c)
    combineRow op src sy lo hi r yy (b.setByte yy c v) (c + 1) (p + 1) n

/-- The rows loop of `combine`: `n` destination rows `yy, yy+1, …` combined with source rows
`sy, sy+1, …`, each by `combineRow` over the bytes `c0 … c0 + nc - 1`. -/
def combineRows (op : CombOp) (src : Bitmap) (lo hi r c0 p0 nc : Nat) :
    Bitmap → Nat → Nat → Nat → Bitmap
  | b, _, _, 0 => b
  | b, yy, sy, n + 1 =>
    combineRows op src lo hi r c0 p0 nc (combineRow op src sy lo hi r yy b c0 p0 nc)
      (yy + 1) (sy + 1) n

/-! ### Clipped byte loops

Carry the previous source byte, so each iteration needs one new source byte.
Pass the byte offsets and the two edge masks in registers. At a clipped right
edge the next source byte can lie beyond the row, where it must read as zero.
The destination has already been clipped, so its accesses need no runtime test.
The subtype records the unchanged length without wrapping the array at runtime.
-/

private abbrev Buffer (size : Nat) := { d : ByteArray // d.size = size }

@[inline] private def glue (shift : UInt16) (prev next : UInt8) : UInt8 :=
  ((prev.toUInt16 * 256 + next.toUInt16) >>> shift).toUInt8

@[inline] private def writeBits (op : CombOp) (shift : UInt16) (prev next mask : UInt8)
    {size : Nat} (d : Buffer size) (i : Nat) (h : i < size) : Buffer size :=
  have hi : i < d.val.size := by rw [d.property]; exact h
  let a := glue shift prev next
  let old := d.val[i]'hi
  let v := mergeByte old (op.combineByte old a) mask
  ⟨d.val.set i v hi, by rw [byteArray_size_set, d.property]⟩

private def blitRow (op : CombOp) (s : @& ByteArray) (stop : Nat) (hs : stop ≤ s.size)
    (shift : UInt16) (last : UInt8) {size : Nat} (d : Buffer size)
    (di si : Nat) (prev mask : UInt8) (n : Nat) (hd : di + n ≤ size) : Buffer size :=
  match n with
  | 0 => d
  | k + 1 =>
    let next := if h' : si < stop then s[si]'(Nat.lt_of_lt_of_le h' hs) else 0
    let out := writeBits op shift prev next (if k = 0 then last else mask) d di (by omega)
    blitRow op s stop hs shift last out (di + 1) (si + 1) next 0xff k (by omega)

-- A machine-word cursor for the long rows. The bounds on both cursors
-- include the final increment, even when that cursor is past the row end.
private theorem succ_idx {i : USize} (h : i.toNat + 1 < USize.size) :
    (i + 1).toNat = i.toNat + 1 := by
  rw [USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt h]

@[specialize] private def blitWide (op : CombOp) (s : @& ByteArray) (stop : USize)
    (hs : stop.toNat ≤ s.size) (align : UInt8 → UInt8 → UInt8) (last : UInt8)
    {size : Nat} (d : Buffer size) (di si : USize) (prev mask : UInt8) (n : Nat)
    (hd : di.toNat + n ≤ size) (hd' : di.toNat + n < USize.size)
    (hs' : si.toNat + n < USize.size) : Buffer size :=
  match n with
  | 0 => d
  | k + 1 =>
    have h : di.toNat < d.val.size := by rw [d.property]; omega
    let next := if h' : si < stop then
      s.uget si (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h') hs) else 0
    let a := align prev next
    let old := d.val.uget di h
    let v := mergeByte old (op.combineByte old a) (if k = 0 then last else mask)
    let out : Buffer size := ⟨d.val.uset di v h, (byteArray_size_set _ _ _ h).trans d.property⟩
    blitWide op s stop hs align last out (di + 1) (si + 1) next 0xff k
      (by rw [succ_idx (by omega)]; omega)
      (by rw [succ_idx (by omega)]; omega)
      (by rw [succ_idx (by omega)]; omega)

private theorem blitWide_eq (op : CombOp) (s : ByteArray) (stop : USize)
    (hs : stop.toNat ≤ s.size) (shift : UInt16) (last : UInt8)
    {size : Nat} (d : Buffer size) (di si : USize) (prev mask : UInt8) (n : Nat)
    (hd : di.toNat + n ≤ size) (hd' : di.toNat + n < USize.size)
    (hs' : si.toNat + n < USize.size) :
    blitWide op s stop hs (glue shift) last d di si prev mask n hd hd' hs' =
      blitRow op s stop.toNat hs shift last d di.toNat si.toNat prev mask n hd := by
  induction n generalizing d di si prev mask with
  | zero => rfl
  | succ n ih =>
    rw [blitWide, ih, blitRow]
    simp only [succ_idx (i := di) (by omega), succ_idx (i := si) (by omega)]
    rfl

-- Byte-by-byte fallback for offsets outside machine range.
private def blitRows (op : CombOp) (s : @& ByteArray) (ss ds c p nc : Nat)
    (hc : c + nc ≤ ds) (shift : UInt16) (first last : UInt8)
    {size : Nat} (d : Buffer size) (yy sy n : Nat)
    (hd : (yy + n) * ds ≤ size) (hs : (sy + n) * ss ≤ s.size) : Buffer size :=
  match n with
  | 0 => d
  | k + 1 =>
    have hd' : yy * ds + ds ≤ size := by
      rw [← Nat.succ_mul]
      exact Nat.le_trans (Nat.mul_le_mul_right ds (by omega)) hd
    have hs' : sy * ss + ss ≤ s.size := by
      rw [← Nat.succ_mul]
      exact Nat.le_trans (Nat.mul_le_mul_right ss (by omega)) hs
    let prev := if h : p - 1 < ss then s[sy * ss + (p - 1)]'(by omega) else 0
    let row := blitRow op s (sy * ss + ss) hs' shift last d (yy * ds + c) (sy * ss + p)
      prev first nc (by omega)
    blitRows op s ss ds c p nc hc shift first last row (yy + 1) (sy + 1) k
      (by rwa [show yy + 1 + k = yy + (k + 1) by omega])
      (by rwa [show sy + 1 + k = sy + (k + 1) by omega])

-- Preflight the cursor bounds once per placement. Both offsets advance
-- by a stride each row. The final destination offset can point past the
-- buffer by c bytes and the low source byte may lie beyond the row end.
private theorem cursor_add {i j : USize} (h : i.toNat + j.toNat < USize.size) :
    (i + j).toNat = i.toNat + j.toNat := by
  rw [USize.toNat_add, Nat.mod_eq_of_lt h]

@[specialize] private def blitAt (op : CombOp) (s : @& ByteArray) (ss ds : USize) (c p nc : Nat)
    (prev next : USize) (ep : prev.toNat = p - 1) (en : next.toNat = p)
    (hc : c + nc ≤ ds.toNat) (hp : p - 1 < ss.toNat)
    (align : UInt8 → UInt8 → UInt8) (first last : UInt8)
    {size : Nat} (d : Buffer size) (di si : USize) (n : Nat)
    (hd : di.toNat + n * ds.toNat ≤ size + c) (hs : si.toNat + n * ss.toNat ≤ s.size)
    (fitD : size + c < USize.size) (fitS : s.size + p + nc < USize.size) : Buffer size :=
  match n with
  | 0 => d
  | k + 1 =>
    have hd' : di.toNat + (k * ds.toNat + ds.toNat) ≤ size + c := by
      rw [Nat.succ_mul] at hd; exact hd
    have hs' : si.toNat + (k * ss.toNat + ss.toNat) ≤ s.size := by
      rw [Nat.succ_mul] at hs; exact hs
    let prevIdx := si + prev
    let nextIdx := si + next
    let limit := si + ss
    have prevOk : prevIdx.toNat < s.size := by
      unfold prevIdx
      rw [cursor_add (by omega)]
      omega
    have nextOk : nextIdx.toNat + nc < USize.size := by
      unfold nextIdx
      rw [cursor_add (by omega)]
      omega
    let out := blitWide op s limit (by unfold limit; rw [cursor_add (by omega)]; omega)
      align last d di nextIdx (s.uget prevIdx prevOk) first nc (by omega) (by omega) nextOk
    blitAt op s ss ds c p nc prev next ep en hc hp align first last out (di + ds) (si + ss) k
      (by rw [cursor_add (by omega)]; omega) (by rw [cursor_add (by omega)]; omega) fitD fitS

private theorem blitAt_eq (op : CombOp) (s : ByteArray) (ss ds : USize) (c p nc : Nat)
    (prev next : USize) (ep : prev.toNat = p - 1) (en : next.toNat = p)
    (hc : c + nc ≤ ds.toNat) (hp : p - 1 < ss.toNat) (shift : UInt16) (first last : UInt8)
    {size : Nat} (d : Buffer size) (di si : USize) (n : Nat)
    (hd : di.toNat + n * ds.toNat ≤ size + c) (hs : si.toNat + n * ss.toNat ≤ s.size)
    (fitD : size + c < USize.size) (fitS : s.size + p + nc < USize.size)
    (yy sy : Nat) (ed : di.toNat = yy * ds.toNat + c) (es : si.toNat = sy * ss.toNat)
    (hd' : (yy + n) * ds.toNat ≤ size) (hs' : (sy + n) * ss.toNat ≤ s.size) :
    blitAt op s ss ds c p nc prev next ep en hc hp (glue shift) first last d di si n hd hs fitD fitS =
      blitRows op s ss.toNat ds.toNat c p nc hc shift first last d yy sy n hd' hs' := by
  induction n generalizing d di si yy sy with
  | zero => rfl
  | succ n ih =>
    rw [Nat.succ_mul] at hd hs
    rw [blitAt, blitRows, ih _ (di + ds) (si + ss) _ _ (yy + 1) (sy + 1)
      (by rw [cursor_add (by omega), Nat.succ_mul]; omega)
      (by rw [cursor_add (by omega), Nat.succ_mul]; omega)
      (by rwa [show yy + 1 + n = yy + (n + 1) by omega])
      (by rwa [show sy + 1 + n = sy + (n + 1) by omega]), blitWide_eq, dite_eq_left hp]
    have atNat (i : USize) (h : i.toNat < s.size) : s.uget i h = s[i.toNat] := rfl
    simp only [atNat, cursor_add (i := si) (j := ss) (by omega),
      cursor_add (i := si) (j := next) (by omega),
      cursor_add (i := si) (j := prev) (by omega), ep, en, ed, es]

-- Both buffers below 2³⁰ bytes leave room for the final increments and
-- source overread cursor even on machines with a 32-bit USize.
private def blit (op : CombOp) (s : @& ByteArray) (ss ds c p nc : Nat)
    (hc : c + nc ≤ ds) (shift : UInt16) (first last : UInt8)
    {size : Nat} (d : Buffer size) (yy sy n : Nat)
    (hd : (yy + n) * ds ≤ size) (hs : (sy + n) * ss ≤ s.size) : Buffer size :=
  if h : 0 < n ∧ p - 1 < ss ∧ size < 2 ^ 30 ∧ s.size < 2 ^ 30 then
    have := USize.le_size
    have bs := Nat.le_trans (Nat.le_mul_of_pos_left ss (by omega : 0 < sy + n)) hs
    have bd := Nat.le_trans (Nat.le_mul_of_pos_left ds (by omega : 0 < yy + n)) hd
    have hd' : yy * ds + n * ds ≤ size := by rwa [← Nat.add_mul]
    have hs' : sy * ss + n * ss ≤ s.size := by rwa [← Nat.add_mul]
    let dst := USize.ofNatLT (yy * ds + c) (by omega)
    let src := USize.ofNatLT (sy * ss) (by omega)
    let pitch := USize.ofNatLT ds (by omega)
    let span := USize.ofNatLT ss (by omega)
    have hd₀ : dst.toNat + n * pitch.toNat ≤ size + c := by
      simp only [dst, pitch, USize.toNat_ofNatLT]; omega
    have hs₀ : src.toNat + n * span.toNat ≤ s.size := by simpa [src, span]
    let prev := USize.ofNatLT (p - 1) (by omega)
    let next := USize.ofNatLT p (by omega)
    if shift = 8 then
      blitAt op s span pitch c p nc prev next (by simp [prev]) (by simp [next])
        (by simpa [pitch]) (by simpa [span] using h.2.1)
        (fun a b => glue 8 a b) first last d dst src n hd₀ hs₀ (by omega) (by omega)
    else
      blitAt op s span pitch c p nc prev next (by simp [prev]) (by simp [next])
        (by simpa [pitch]) (by simpa [span] using h.2.1)
        (fun a b => glue shift a b) first last d dst src n hd₀ hs₀ (by omega) (by omega)
  else blitRows op s ss ds c p nc hc shift first last d yy sy n hd hs

private theorem blit_eq (op : CombOp) (s : ByteArray) (ss ds c p nc : Nat)
    (hc : c + nc ≤ ds) (shift : UInt16) (first last : UInt8)
    {size : Nat} (d : Buffer size) (yy sy n : Nat)
    (hd : (yy + n) * ds ≤ size) (hs : (sy + n) * ss ≤ s.size) :
    blit op s ss ds c p nc hc shift first last d yy sy n hd hs =
      blitRows op s ss ds c p nc hc shift first last d yy sy n hd hs := by
  unfold blit
  split
  · dsimp only
    split
    · subst shift
      rw [blitAt_eq (yy := yy) (sy := sy) (shift := 8)]
      all_goals simp only [USize.toNat_ofNatLT] <;> assumption
    · rw [blitAt_eq (yy := yy) (sy := sy) (shift := shift)]
      all_goals simp only [USize.toNat_ofNatLT] <;> assumption
  · rfl

private theorem sourceByte (s : Bitmap) {y : Nat} (hy : y < s.height) (p : Nat)
    (hs : y * s.stride + s.stride ≤ s.data.size) :
    (if h : y * s.stride + p < y * s.stride + s.stride then
      s.data[y * s.stride + p]'(Nat.lt_of_lt_of_le h hs) else 0) = s.rowByte y p := by
  by_cases hp : p < s.stride
  · rw [dite_eq_left (Nat.add_lt_add_left hp _), rowByte, dite_eq_left ⟨hy, hp⟩]
  · rw [dite_eq_right (by omega), rowByte, dite_eq_right (by omega)]

private theorem fullMask {lo hi c : Nat} (hl : lo ≤ 8 * c) (hh : 8 * c + 8 ≤ hi) :
    colMask lo hi c = 0xff := by
  rw [colMask, Nat.sub_eq_zero_of_le hl, Nat.min_eq_right (show 8 ≤ hi - 8 * c by omega)]
  rfl

-- Inline so the bitmap record can be released before the first byte write.
@[inline] private def pack (b : Bitmap) (out : Buffer (b.stride * b.height)) : Bitmap :=
  ⟨b.width, b.height, out.val, out.property⟩

private theorem blitRow_eq (op : CombOp) (s : Bitmap) (sy lo hi r yy : Nat)
    (hs : sy * s.stride + s.stride ≤ s.data.size) (hy : sy < s.height)
    (n : Nat) (b : Bitmap) (c p : Nat) (mask last : UInt8)
    (hyy : yy < b.height) (hc : c + n ≤ b.stride)
    (hd : yy * b.stride + c + n ≤ b.stride * b.height)
    (hl : lo ≤ 8 * (c + 1)) (hh : 8 * (c + n - 1) < hi)
    (hm : 1 < n → mask = colMask lo hi c)
    (he : last = colMask lo hi (c + n - 1)) :
    pack b (blitRow op s.data (sy * s.stride + s.stride) hs (8 - r).toUInt16 last
      ⟨b.data, b.size_eq⟩ (yy * b.stride + c) (sy * s.stride + p)
      (s.rowByte sy (p - 1)) mask n hd) = combineRow op s sy lo hi r yy b c p n := by
  induction n generalizing b c p mask with
  | zero => rfl
  | succ n ih =>
    have hmask : (if n = 0 then last else mask) = colMask lo hi c := by
      split
      · subst n; simpa using he
      · exact hm (by omega)
    have hbc : yy < b.height ∧ c < b.stride := ⟨hyy, by omega⟩
    have hi' : yy * b.stride + c < b.data.size := by rw [b.size_eq]; unfold stride at *; omega
    let a := alignByte (s.rowByte sy (p - 1)) (s.rowByte sy p) r
    let old := b.data[yy * b.stride + c]'hi'
    let v := mergeByte old (op.combineByte old a) (colMask lo hi c)
    let out := b.data.set (yy * b.stride + c) v hi'
    have ho : out.size = b.data.size := by unfold out; rw [byteArray_size_set]
    let b' : Bitmap := ⟨b.width, b.height, out, ho.trans b.size_eq⟩
    have step := ih b' (c + 1) (p + 1) 0xff hyy
      (by change c + 1 + n ≤ b.stride; omega)
      (by change yy * b.stride + (c + 1) + n ≤ b.stride * b.height; omega)
      (by omega) (by omega)
      (fun _ => (fullMask (by omega) (by omega)).symm)
      (by rwa [show c + 1 + n = c + (n + 1) by omega])
    rw [blitRow]
    simp only [hmask, sourceByte s hy p hs]
    rw [combineRow, show b.rowByte yy c = old by rw [rowByte, dite_eq_left hbc],
      setByte, dite_eq_left hbc]
    simp only [Nat.add_assoc, Nat.add_sub_cancel] at step ⊢
    exact step

private theorem rows_bound (b : Bitmap) {y n : Nat} (h : y + n ≤ b.height) :
    (y + n) * b.stride ≤ b.stride * b.height := by
  rw [Nat.mul_comm b.stride]
  exact Nat.mul_le_mul_right _ h

private theorem blitRows_eq (op : CombOp) (s : Bitmap) (lo hi r c p nc : Nat)
    (hl : lo ≤ 8 * (c + 1)) (hh : 8 * (c + nc - 1) < hi)
    (n : Nat) (b : Bitmap) (yy sy : Nat) (hc : c + nc ≤ b.stride)
    (hd : yy + n ≤ b.height) (hs : sy + n ≤ s.height) :
    pack b (blitRows op s.data s.stride b.stride c p nc hc (8 - r).toUInt16
      (colMask lo hi c) (colMask lo hi (c + nc - 1))
      ⟨b.data, b.size_eq⟩ yy sy n (rows_bound b hd)
      (by rw [s.size_eq]; exact rows_bound s hs)) =
      combineRows op s lo hi r c p nc b yy sy n := by
  induction n generalizing b yy sy with
  | zero => rfl
  | succ n ih =>
    have hb : yy * b.stride + b.stride ≤ b.stride * b.height := by
      rw [← Nat.succ_mul]; exact rows_bound b (y := yy) (n := 1) (by omega)
    have hy : sy < s.height := by omega
    have hstop : sy * s.stride + s.stride ≤ s.data.size := by
      rw [s.size_eq, ← Nat.succ_mul]; exact rows_bound s (y := sy) (n := 1) hy
    have prev : (if h : p - 1 < s.stride then s.data[sy * s.stride + (p - 1)]'(by omega)
        else 0) = s.rowByte sy (p - 1) := by
      by_cases hp : p - 1 < s.stride
      · rw [dite_eq_left hp, rowByte, dite_eq_left ⟨hy, hp⟩]
      · rw [dite_eq_right hp, rowByte, dite_eq_right (by omega)]
    rw [blitRows, combineRows, ← blitRow_eq op s sy lo hi r yy hstop hy nc b c p
      (colMask lo hi c) (colMask lo hi (c + nc - 1)) (by omega) hc (by omega)
      hl hh (fun _ => rfl) rfl]
    simp only [prev]
    generalize blitRow op _ _ _ _ _ _ _ _ _ _ _ _ = row
    exact ih (pack b row) (yy + 1) (sy + 1) hc (by change yy + 1 + n ≤ b.height; omega) (by omega)

/-- Combines `src`, placed with its top-left pixel at the signed position `(x, y)` of `dst`,
into `dst` with operator `op` (T.88 8.2; see the module doc). Pixels outside the overlap and
the size of `dst` are unchanged; total for all coordinates. -/
def combine (dst src : Bitmap) (x y : Int) (op : CombOp) : Bitmap :=
  let x0 := max x 0
  let x1 := min (x + src.width) dst.width
  let y0 := max y 0
  let y1 := min (y + src.height) dst.height
  if overlap : x0 < x1 ∧ y0 < y1 then
    let lo := x0.toNat
    let hi := x1.toNat
    let r := ((-x) % 8).toNat
    let c0 := lo / 8
    let p0 := ((c0 : Int) - (x + r) / 8 + 1).toNat
    let nc := (hi - 1) / 8 + 1 - c0
    have hc : c0 + nc ≤ dst.stride := by unfold stride strideOf; omega
    pack dst (blit op src.data src.stride dst.stride c0 p0 nc hc (8 - r).toUInt16
      (colMask lo hi c0) (colMask lo hi (c0 + nc - 1)) ⟨dst.data, dst.size_eq⟩
      y0.toNat (y0 - y).toNat (y1 - y0).toNat
      (rows_bound dst (by omega)) (by rw [src.size_eq]; exact rows_bound src (by omega)))
  else dst

/-- The packed loop with precomputed edge masks gives the original byte-level
combination exactly, including padding bits and arbitrary signed clipping. -/
theorem combine_eq (dst src : Bitmap) (x y : Int) (op : CombOp) :
    dst.combine src x y op =
    let x0 := max x 0
    let x1 := min (x + src.width) dst.width
    let y0 := max y 0
    let y1 := min (y + src.height) dst.height
    if x0 < x1 ∧ y0 < y1 then
      let lo := x0.toNat
      let hi := x1.toNat
      let r := ((-x) % 8).toNat
      let c0 := lo / 8
      let p0 := ((c0 : Int) - (x + r) / 8 + 1).toNat
      let nc := (hi - 1) / 8 + 1 - c0
      combineRows op src lo hi r c0 p0 nc dst y0.toNat (y0 - y).toNat (y1 - y0).toNat
    else dst := by
  unfold combine
  dsimp only
  split
  · rw [blit_eq]
    exact blitRows_eq op src _ _ _ _ _ _ (by omega) (by omega) _ dst _ _ _
      (by omega) (by omega)
  · rfl

end Bitmap
end JBIG2
