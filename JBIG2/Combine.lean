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
  with `setByte` on the uniquely owned destination (in place).

Source bits outside the source (padding bits, the byte before column 0) only ever land
under a cleared mask bit, so raw `rowByte` reads suffice. Destination padding bits may
change (they are don't-care, `JBIG2/Bitmap.lean`). Loops are structurally recursive on a
row count and a byte count; the hot loop uses `Nat` indices below the buffer size and
`UInt8`/`UInt16` arithmetic only.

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

/-- Combines `src`, placed with its top-left pixel at the signed position `(x, y)` of `dst`,
into `dst` with operator `op` (T.88 8.2; see the module doc). Pixels outside the overlap and
the size of `dst` are unchanged; total for all coordinates. -/
def combine (dst src : Bitmap) (x y : Int) (op : CombOp) : Bitmap :=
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
  else dst

end Bitmap

end JBIG2
