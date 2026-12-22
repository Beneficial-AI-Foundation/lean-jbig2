import JBIG2.Region

/-!
# Packed bitmaps (Plan.md §5.1, §5.4 "Bitmaps are packed", §6 items 2 and 6; T.88 6.2, 8.2)

The decoder's bitmap: one bit per pixel, rows padded to a byte, stored in one `ByteArray`
(`Bitmap.data`) whose size is proved to be `stride * height` with `stride = ⌈width / 8⌉`
(`Bitmap.strideOf`). Pixel `(x, y)` (column `x`, row `y`, origin at the top left) is bit
`7 - x % 8` of byte `y * stride + x / 8`: **most significant bit first**, and a pixel value
of **1 is black** (T.88 6.2 bitmap conventions; the layout of jbig2dec `jbig2_image.c`,
whose stride is `((width - 1) >> 3) + 1`, and of a PBM P4 raster).

* `Bitmap.new L w h fill` checks the size with `checkBitmapSize` (Plan.md §3 rule 3:
  sides against `maxPageSide`, area in `Nat` against `maxPageArea`) **before** allocating;
  `Bitmap.alloc` reserves the full packed size and `pushN` fills it from shared 4 KiB
  blocks. Striped page growth uses the same fill with a nonempty prefix.
* `get b x y` is total: every pixel outside the bitmap reads as 0 (`false`), as the
  template pixels of 6.2.5.3 and 6.3.5.3 require; `getI` takes `Int` coordinates.
  `set b x y v` is total too: a write outside the bitmap changes nothing. Indexing is by
  `Nat` with a proof (compiled to unchecked byte access), never `!`.
* Row access for the region decoders: `rowByte` (the raw byte, 0 outside), `byteAt` (the
  byte with the bits beyond the width cleared, so that `bitAt (byteAt b y c) k =
  get b (8 * c + k) y` exactly, `bitAt_byteAt`) and `setByte` (a whole-byte write).
* `pbm b pad`: the PBM P4 raster (rows of `stride` bytes, MSB first, 1 = black) with the
  padding bits set to `pad`.

**Padding bits are don't-care.** The bits of the last byte of a row beyond `width` are not
constrained by any invariant: `get` never reads them, `byteAt` and `pbm` mask them. So no
writer (whole-byte decoders, word-level blits of 3.2) has a padding obligation to prove,
and every statement about a bitmap goes through `get` / `toSpec` (`JBIG2Spec/Bitmap.lean`).
jbig2dec's `--hash` hashes its raw buffer, whose padding bits keep the page's default pixel
value (`jbig2_page.c` clears the page with `0xFF` for default pixel 1, `jbig2_image.c`
compose masks the right edge): to reproduce its hash use `pbm b defaultPixel`.

Buffers stay uniquely owned (Plan.md §6 item 2): `set`/`setByte` rebuild the record from
its fields, so a uniquely referenced bitmap is updated in place.

**Source caveat.** No text of T.88 has been read in this project (`docs/standard.md` §1);
the conventions above come from jbig2dec `jbig2_image.c`, `jbig2_page.c`, `jbig2dec.c` at
commit `27817ffbb6aa4ba9d3ef4601538c1f83a74de5b9` (read only, nothing copied) and agree with
SerenityOS and hayro-jbig2 as surveyed in `docs/standard.md` §1.2.
-/

namespace JBIG2

/-- The number of bytes of one packed row of a bitmap of width `w`: `⌈w / 8⌉`. -/
@[inline] def Bitmap.strideOf (w : Nat) : Nat := (w + 7) / 8

/-- A packed bitmap (see the module doc): `width × height` pixels, rows of
`strideOf width` bytes, most significant bit first, 1 = black. -/
structure Bitmap where
  /-- Width in pixels. -/
  width : Nat
  /-- Height in pixels (rows). -/
  height : Nat
  /-- The packed rows, row 0 first. -/
  data : ByteArray
  /-- The buffer holds exactly `height` rows of `strideOf width` bytes. -/
  size_eq : data.size = Bitmap.strideOf width * height

namespace Bitmap

/-! ### Bits of a byte (MSB first) -/

/-- Bit `k` of a byte counted from the most significant bit (`k = 0` is the leftmost pixel
of the byte). -/
@[inline] def bitAt (byte : UInt8) (k : Nat) : Bool :=
  (byte >>> (7 - k).toUInt8) &&& 1 != 0

/-- The byte with only bit `k` (MSB first) set. -/
@[inline] def maskAt (k : Nat) : UInt8 := (0x80 : UInt8) >>> k.toUInt8

/-- The byte with bit `k` (MSB first) set to `v` and every other bit unchanged. -/
@[inline] def setBitAt (byte : UInt8) (k : Nat) (v : Bool) : UInt8 :=
  if v then byte ||| maskAt k else (byte ||| maskAt k) ^^^ maskAt k

/-- The byte whose `r` leftmost bits are set (`0` for `r = 0`, `0xFF` for `r ≥ 8`). -/
@[inline] def headMask (r : Nat) : UInt8 :=
  if r < 8 then ((0xff00 : UInt16) >>> r.toUInt16).toUInt8 else 0xff

private theorem bne_toNat (a b : UInt8) : (a != b) = (a.toNat != b.toNat) := by
  by_cases h : a = b
  · subst h; exact (bne_self_eq_false a).trans (bne_self_eq_false a.toNat).symm
  · have : a.toNat ≠ b.toNat := fun e => h (UInt8.toNat_inj.mp e)
    rw [bne_iff_ne.mpr h, bne_iff_ne.mpr this]

/-- `bitAt` is bit `7 - k` of the byte's value. -/
theorem bitAt_eq (byte : UInt8) {k : Nat} (hk : k < 8) :
    bitAt byte k = byte.toNat.testBit (7 - k) := by
  have h1 : ((7 - k).toUInt8).toNat % 8 = 7 - k := by
    simp only [Nat.toUInt8, UInt8.toNat_ofNat']; omega
  unfold bitAt
  rw [bne_toNat, UInt8.toNat_and, UInt8.toNat_shiftRight, h1, Nat.testBit]
  simp [Nat.and_comm]

/-- The value of `maskAt k` is `2 ^ (7 - k)`. -/
theorem maskAt_toNat {k : Nat} (hk : k < 8) : (maskAt k).toNat = 2 ^ (7 - k) := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases this with h|h|h|h|h|h|h|h <;> subst h <;> rfl

/-- `setBitAt byte k v` has bit `j` equal to `v` when `j = k` and to the old bit otherwise. -/
theorem bitAt_setBitAt (byte : UInt8) {k j : Nat} (hk : k < 8) (hj : j < 8) (v : Bool) :
    bitAt (setBitAt byte k v) j = if j = k then v else bitAt byte j := by
  rw [bitAt_eq _ hj, bitAt_eq _ hj]
  unfold setBitAt
  cases v <;> simp only [Bool.false_eq_true, ite_true, ite_false, UInt8.toNat_or,
    UInt8.toNat_xor, maskAt_toNat hk, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow] <;>
    by_cases h : j = k
  all_goals first
    | (subst h; simp)
    | (have h' : (7 - k = 7 - j) = False := by simp; omega
       simp [h, h'])

/-- Bits of a conjunction of bytes. -/
theorem bitAt_and (a b : UInt8) {k : Nat} (hk : k < 8) :
    bitAt (a &&& b) k = (bitAt a k && bitAt b k) := by
  rw [bitAt_eq _ hk, bitAt_eq _ hk, bitAt_eq _ hk, UInt8.toNat_and, Nat.testBit_and]

/-- Bits of a disjunction of bytes. -/
theorem bitAt_or (a b : UInt8) {k : Nat} (hk : k < 8) :
    bitAt (a ||| b) k = (bitAt a k || bitAt b k) := by
  rw [bitAt_eq _ hk, bitAt_eq _ hk, bitAt_eq _ hk, UInt8.toNat_or, Nat.testBit_or]

/-- Every bit of `0` is clear. -/
theorem bitAt_zero (k : Nat) : bitAt 0 k = false := by
  unfold bitAt
  rw [bne_toNat, UInt8.toNat_and, UInt8.toNat_shiftRight]
  simp

/-- Every bit of `0xFF` is set. -/
theorem bitAt_ff {k : Nat} (hk : k < 8) : bitAt 0xFF k = true := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases this with h|h|h|h|h|h|h|h <;> subst h <;> rfl

/-- `headMask r` has exactly its `r` leftmost bits set. -/
theorem bitAt_headMask {r k : Nat} (hr : r ≤ 8) (hk : k < 8) :
    bitAt (headMask r) k = decide (k < r) := by
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  have hr' : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 := by
    omega
  rcases hr' with h|h|h|h|h|h|h|h|h <;> subst h <;>
    rcases hk' with h|h|h|h|h|h|h|h <;> subst h <;> rfl

/-! ### Byte arrays -/

/-- Size of a `ByteArray` after `set` (missing from core v4.36). -/
theorem byteArray_size_set (a : ByteArray) (i : Nat) (v : UInt8) (h : i < a.size) :
    (a.set i v h).size = a.size := by
  cases a; simp [ByteArray.set, ByteArray.size]

/-- Reading a `ByteArray` after `set` (missing from core v4.36). -/
theorem byteArray_getElem_set (a : ByteArray) (i : Nat) (v : UInt8) (h : i < a.size) (j : Nat)
    (hj : j < (a.set i v h).size) :
    (a.set i v h)[j] = if i = j then v else a[j]'(by rw [byteArray_size_set] at hj; exact hj) := by
  cases a
  simp only [ByteArray.set, ByteArray.getElem_eq_getElem_data, Array.getElem_set]

/-- Reading a `ByteArray` after `push` (missing from core v4.36). -/
theorem byteArray_getElem_push (a : ByteArray) (v : UInt8) (j : Nat)
    (hj : j < (a.push v).size) :
    (a.push v)[j] = if h : j < a.size then a[j] else v := by
  cases a
  simp only [ByteArray.push, ByteArray.getElem_eq_getElem_data, Array.getElem_push]
  rfl

-- The scalar loop for very short buffers and arbitrary non-bitmap bytes.
private def pushBytes (acc : ByteArray) (v : UInt8) : Nat → ByteArray
  | 0 => acc
  | n + 1 => pushBytes (acc.push v) v n

-- Build the two read-only fill blocks once, by doubling a single byte.
private def makeBlock (v : UInt8) : Nat → ByteArray
  | 0 => ByteArray.empty.push v
  | k + 1 =>
    let b := makeBlock v k
    b.fastAppend b

private def blockSize : Nat := 4096
private def whiteBlock := makeBlock 0 12
private def blackBlock := makeBlock 0xff 12

private def appendBlocks (block : @& ByteArray) (acc : ByteArray) : Nat → ByteArray
  | 0 => acc
  | n + 1 => appendBlocks block (acc.fastAppend block) n

-- `alloc` starts with capacity for the entire bitmap. Page growth also uses
-- this function, so keep geometric growth when more capacity is needed.
private def fillBytes (block : @& ByteArray) (acc : ByteArray) (n : Nat) : ByteArray :=
  let dst := appendBlocks block acc (n / blockSize)
  let tail := n % blockSize
  if tail = 0 then dst else block.copySlice 0 dst dst.size tail false

/-- Append `n` copies of `v`, preserving the original prefix. Bulk copies of
white and black blocks cover bitmap allocation and striped page growth. -/
def pushN (acc : ByteArray) (v : UInt8) (n : Nat) : ByteArray :=
  if n < 4 then pushBytes acc v n
  else if v = 0 then fillBytes whiteBlock acc n
  else if v = 0xff then fillBytes blackBlock acc n
  else pushBytes acc v n

private theorem pushBytes_data (acc : ByteArray) (v : UInt8) (n : Nat) :
    (pushBytes acc v n).data = acc.data ++ Array.replicate n v := by
  induction n generalizing acc with
  | zero => simp [pushBytes]
  | succ n ih => simp [pushBytes, ih, Array.replicate_succ']

private theorem makeBlock_data (v : UInt8) (k : Nat) :
    (makeBlock v k).data = Array.replicate (2 ^ k) v := by
  induction k with
  | zero => rfl
  | succ k ih => simp [makeBlock, ih, Nat.pow_succ, Nat.mul_two]

private theorem appendBlocks_data (block acc : ByteArray) (v : UInt8)
    (h : block.data = Array.replicate blockSize v) (n : Nat) :
    (appendBlocks block acc n).data = acc.data ++ Array.replicate (blockSize * n) v := by
  induction n generalizing acc with
  | zero => simp [appendBlocks]
  | succ n ih =>
    rw [appendBlocks, ih, ByteArray.fastAppend_eq, ByteArray.data_append, h,
      Array.append_assoc, Array.replicate_append_replicate, Nat.mul_succ, Nat.add_comm blockSize]

private theorem fillBytes_data (block acc : ByteArray) (v : UInt8)
    (h : block.data = Array.replicate blockSize v) (n : Nat) :
    (fillBytes block acc n).data = acc.data ++ Array.replicate n v := by
  have tail := Nat.mod_lt n (show 0 < blockSize by decide)
  have total := Nat.div_add_mod n blockSize
  unfold fillBytes
  dsimp only
  split
  · rename_i hz
    rw [appendBlocks_data _ _ _ h, show blockSize * (n / blockSize) = n by omega]
  · have suffix (d : ByteArray) (i : Nat) : d.extract (d.size + i) d.data.size = ByteArray.empty := by
      rw [ByteArray.extract_eq_empty_iff, ByteArray.size_data]; omega
    rw [ByteArray.copySlice_eq_append, ByteArray.extract_zero_size, suffix]
    simp only [ByteArray.data_append, ByteArray.data_extract, ByteArray.data_empty,
      Array.append_empty, Nat.zero_add, h, Array.extract_replicate, Nat.sub_zero,
      Nat.min_eq_left (Nat.le_of_lt tail), appendBlocks_data _ _ _ h, Array.append_assoc,
      Array.replicate_append_replicate, total]

private theorem pushN_data (acc : ByteArray) (v : UInt8) (n : Nat) :
    (pushN acc v n).data = acc.data ++ Array.replicate n v := by
  unfold pushN
  split
  · exact pushBytes_data _ _ _
  split
  · subst v; exact fillBytes_data _ _ _ (makeBlock_data 0 12) _
  split
  · subst v; exact fillBytes_data _ _ _ (makeBlock_data 0xff 12) _
  · exact pushBytes_data _ _ _

/-- Size after `pushN`. -/
theorem size_pushN (acc : ByteArray) (v : UInt8) (n : Nat) :
    (pushN acc v n).size = acc.size + n := by
  rw [← ByteArray.size_data, pushN_data, Array.size_append, Array.size_replicate,
    ByteArray.size_data]

/-- Bytes after `pushN`: the old bytes, then `v`. -/
theorem getElem_pushN (acc : ByteArray) (v : UInt8) (n i : Nat)
    (hi : i < (pushN acc v n).size) :
    (pushN acc v n)[i] = if h : i < acc.size then acc[i] else v := by
  simp only [ByteArray.getElem_eq_getElem_data, pushN_data, Array.getElem_append,
    Array.getElem_replicate, ByteArray.size_data]

/-! ### Indices -/

/-- A byte index `y * s + c` of a row `y < h` and a column byte `c < s` is in a buffer of
`s * h` bytes. -/
theorem index_lt {s h y c : Nat} (hy : y < h) (hc : c < s) : y * s + c < s * h := by
  have : (y + 1) * s ≤ h * s := Nat.mul_le_mul_right s hy
  rw [Nat.succ_mul] at this
  rw [Nat.mul_comm s h]
  omega

/-- Byte indices of distinct (row, column byte) pairs are distinct. -/
theorem index_inj {s y y' c c' : Nat} (hc : c < s) (hc' : c' < s)
    (h : y * s + c = y' * s + c') : y = y' ∧ c = c' := by
  have hs : 0 < s := by omega
  have e1 : (y * s + c) / s = y := by
    rw [Nat.mul_comm, Nat.mul_add_div hs, Nat.div_eq_of_lt hc]; omega
  have e2 : (y' * s + c') / s = y' := by
    rw [Nat.mul_comm, Nat.mul_add_div hs, Nat.div_eq_of_lt hc']; omega
  have e3 : (y * s + c) % s = c := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
  have e4 : (y' * s + c') % s = c' := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc']
  constructor
  · rw [← e1, ← e2, h]
  · rw [← e3, ← e4, h]

/-- The byte of a pixel inside the width is inside the stride. -/
theorem div8_lt_strideOf {x w : Nat} (h : x < w) : x / 8 < strideOf w := by
  unfold strideOf; omega

/-! ### Bitmaps -/

/-- The row stride of a bitmap in bytes, `⌈width / 8⌉`. -/
@[inline] def stride (b : Bitmap) : Nat := strideOf b.width

private theorem getIdx_lt (b : Bitmap) {x y : Nat} (h : x < b.width ∧ y < b.height) :
    y * b.stride + x / 8 < b.data.size := by
  rw [b.size_eq]; exact index_lt h.2 (div8_lt_strideOf h.1)

/-- Unchecked allocation of a `w × h` bitmap with every pixel equal to `fill` (padding bits
included). Callers check the size against `Limits` first; `new` does. -/
def alloc (w h : Nat) (fill : Bool) : Bitmap where
  width := w
  height := h
  data := pushN (ByteArray.emptyWithCapacity (strideOf w * h)) (if fill then 0xFF else 0)
    (strideOf w * h)
  size_eq := by rw [size_pushN]; exact Nat.zero_add _

/-- Allocates a `w × h` bitmap with every pixel equal to `fill` after checking the size
against `Limits` (`checkBitmapSize`: sides, then the area in `Nat`), reporting a failure at
`stage` and `offset` (Plan.md §3 rule 3). -/
def new (L : Limits) (w h : Nat) (fill : Bool) (stage : Stage := .page) (offset : Nat := 0) :
    Except Error Bitmap := do
  checkBitmapSize L w h stage offset
  pure (alloc w h fill)

/-- Pixel `(x, y)`; `false` (0, white) outside the bitmap. -/
@[inline] def get (b : Bitmap) (x y : Nat) : Bool :=
  if h : x < b.width ∧ y < b.height then
    bitAt (b.data[y * b.stride + x / 8]'(getIdx_lt b h)) (x % 8)
  else false

/-- Pixel at signed coordinates; `false` at negative ones and outside the bitmap. -/
@[inline] def getI (b : Bitmap) (x y : Int) : Bool :=
  match x, y with
  | .ofNat x, .ofNat y => b.get x y
  | _, _ => false

/-- Sets pixel `(x, y)` to `v`; a no-op outside the bitmap. -/
@[inline] def set (b : Bitmap) (x y : Nat) (v : Bool) : Bitmap :=
  if h : x < b.width ∧ y < b.height then
    let i := y * b.stride + x / 8
    have hi : i < b.data.size := getIdx_lt b h
    { width := b.width, height := b.height,
      data := b.data.set i (setBitAt (b.data[i]'hi) (x % 8) v) hi,
      size_eq := by rw [byteArray_size_set]; exact b.size_eq }
  else b

/-- The raw byte `c` of row `y` (padding bits included); `0` outside the buffer. -/
@[inline] def rowByte (b : Bitmap) (y c : Nat) : UInt8 :=
  if h : y < b.height ∧ c < b.stride then
    b.data[y * b.stride + c]'(by rw [b.size_eq]; exact index_lt h.1 h.2)
  else 0

/-- Byte `c` of row `y` holding pixels `8c … 8c+7` MSB first, with every pixel outside the
bitmap (padding bits, rows or bytes outside) read as 0 (`bitAt_byteAt`). -/
@[inline] def byteAt (b : Bitmap) (y c : Nat) : UInt8 :=
  if 8 * c + 8 ≤ b.width then b.rowByte y c
  else b.rowByte y c &&& headMask (b.width - 8 * c)

/-- Overwrites byte `c` of row `y` with `v`; a no-op outside the buffer. The bits of `v`
beyond the width land in the padding (don't-care). -/
@[inline] def setByte (b : Bitmap) (y c : Nat) (v : UInt8) : Bitmap :=
  if h : y < b.height ∧ c < b.stride then
    have hi : y * b.stride + c < b.data.size := by rw [b.size_eq]; exact index_lt h.1 h.2
    { width := b.width, height := b.height,
      data := b.data.set (y * b.stride + c) v hi,
      size_eq := by rw [byteArray_size_set]; exact b.size_eq }
  else b

/-- Sets the padding bits of the last byte of every row from row `y - 1` down to row 0 to
`pad` (the loop of `pbm`). -/
def padRows (d : ByteArray) (s : Nat) (keep fillBits : UInt8) : Nat → ByteArray
  | 0 => d
  | y + 1 =>
    let i := y * s + (s - 1)
    let d := if h : i < d.size then d.set i ((d[i] &&& keep) ||| fillBits) h else d
    padRows d s keep fillBits y

/-- The PBM P4 raster of the bitmap (no header): `height` rows of `stride` bytes, MSB
first, 1 = black, with every padding bit equal to `pad` (`false` for a clean raster;
the page's default pixel to reproduce jbig2dec's `--hash`, see the module doc). -/
def pbm (b : Bitmap) (pad : Bool := false) : ByteArray :=
  let r := b.width % 8
  if r = 0 then b.data
  else
    let keep := headMask r
    padRows b.data b.stride keep (if pad then keep ^^^ 0xFF else 0) b.height

/-! ### Lemmas -/

/-- `set` keeps the width. -/
@[simp] theorem width_set (b : Bitmap) (x y : Nat) (v : Bool) : (b.set x y v).width = b.width := by
  unfold set; split <;> rfl

/-- `set` keeps the height. -/
@[simp] theorem height_set (b : Bitmap) (x y : Nat) (v : Bool) :
    (b.set x y v).height = b.height := by
  unfold set; split <;> rfl

/-- `set` keeps the buffer size. -/
theorem size_set (b : Bitmap) (x y : Nat) (v : Bool) :
    (b.set x y v).data.size = b.data.size := by
  rw [(b.set x y v).size_eq, b.size_eq, width_set, height_set]

/-- `setByte` keeps the width. -/
@[simp] theorem width_setByte (b : Bitmap) (y c : Nat) (v : UInt8) :
    (b.setByte y c v).width = b.width := by
  unfold setByte; split <;> rfl

/-- `setByte` keeps the height. -/
@[simp] theorem height_setByte (b : Bitmap) (y c : Nat) (v : UInt8) :
    (b.setByte y c v).height = b.height := by
  unfold setByte; split <;> rfl

/-- `setByte` keeps the buffer size. -/
theorem size_setByte (b : Bitmap) (y c : Nat) (v : UInt8) :
    (b.setByte y c v).data.size = b.data.size := by
  rw [(b.setByte y c v).size_eq, b.size_eq, width_setByte, height_setByte]

/-- `alloc` has the requested width. -/
@[simp] theorem width_alloc (w h : Nat) (fill : Bool) : (alloc w h fill).width = w := rfl

/-- `alloc` has the requested height. -/
@[simp] theorem height_alloc (w h : Nat) (fill : Bool) : (alloc w h fill).height = h := rfl

/-- Outside the bitmap every pixel reads `false`. -/
theorem get_eq_false {b : Bitmap} {x y : Nat} (h : ¬ (x < b.width ∧ y < b.height)) :
    b.get x y = false := by
  unfold get; rw [dite_eq_right h]

private theorem getElem_idx {a : ByteArray} {i j : Nat} (e : i = j) (hi : i < a.size) :
    a[i]'hi = a[j]'(e ▸ hi) := by subst e; rfl

/-- Every pixel of a fresh bitmap is `fill` inside and `false` outside. -/
theorem get_alloc (w h : Nat) (fill : Bool) (x y : Nat) :
    (alloc w h fill).get x y = (decide (x < w ∧ y < h) && fill) := by
  unfold get
  by_cases hin : x < (alloc w h fill).width ∧ y < (alloc w h fill).height
  · rw [dite_eq_left hin]
    simp only [alloc]
    rw [getElem_pushN]
    have hk : x % 8 < 8 := Nat.mod_lt _ (by omega)
    rw [dite_eq_right (by show ¬ (_ < 0); omega)]
    have : decide (x < w ∧ y < h) = true := decide_eq_true hin
    rw [this, Bool.true_and]
    cases fill
    · exact bitAt_zero _
    · exact bitAt_ff hk
  · rw [dite_eq_right hin]
    have : decide (x < w ∧ y < h) = false := decide_eq_false hin
    rw [this, Bool.false_and]

/-- `new` succeeds exactly when `checkBitmapSize` does, and then returns `alloc`. -/
theorem new_eq (L : Limits) (w h : Nat) (fill : Bool) (s : Stage) (o : Nat) :
    new L w h fill s o = (checkBitmapSize L w h s o >>= fun _ => pure (alloc w h fill)) := rfl

/-- Within the limits, `new` returns the allocated bitmap. -/
theorem new_ok {L : Limits} {w h : Nat} (fill : Bool) (s : Stage) (o : Nat)
    (hw : w ≤ L.maxPageSide) (hh : h ≤ L.maxPageSide) (ha : w * h ≤ L.maxPageArea) :
    new L w h fill s o = .ok (alloc w h fill) := by
  rw [new_eq, (checkBitmapSize_ok_iff L w h s o).mpr ⟨hw, hh, ha⟩]
  rfl

/-- A successful `new` returns `alloc` and the size was within the limits. -/
theorem eq_alloc_of_new {L : Limits} {w h : Nat} {fill : Bool} {s : Stage} {o : Nat}
    {b : Bitmap} (hb : new L w h fill s o = .ok b) :
    b = alloc w h fill ∧ w ≤ L.maxPageSide ∧ h ≤ L.maxPageSide ∧ w * h ≤ L.maxPageArea := by
  rw [new_eq] at hb
  cases hc : checkBitmapSize L w h s o with
  | error e => rw [hc] at hb; cases hb
  | ok u =>
    rw [hc] at hb
    cases hb
    exact ⟨rfl, (checkBitmapSize_ok_iff L w h s o).mp hc⟩

/-- A failing size check makes `new` fail with the same error, before any allocation. -/
theorem new_error {L : Limits} {w h : Nat} (fill : Bool) {s : Stage} {o : Nat} {e : Error}
    (hc : checkBitmapSize L w h s o = .error e) : new L w h fill s o = .error e := by
  rw [new_eq, hc]; rfl

/-- Reading after `set`: the written pixel reads `v` when it is inside the bitmap; every
other pixel is unchanged. -/
theorem get_set (b : Bitmap) (x y : Nat) (v : Bool) (x' y' : Nat) :
    (b.set x y v).get x' y' =
      if x' = x ∧ y' = y ∧ x < b.width ∧ y < b.height then v else b.get x' y' := by
  by_cases hin : x < b.width ∧ y < b.height
  · by_cases hin' : x' < b.width ∧ y' < b.height
    · have hs : (b.set x y v).data =
          b.data.set (y * b.stride + x / 8)
            (setBitAt (b.data[y * b.stride + x / 8]'(getIdx_lt b hin)) (x % 8) v)
            (getIdx_lt b hin) := by
        unfold set; rw [dite_eq_left hin]
      have hk : x % 8 < 8 := Nat.mod_lt _ (by omega)
      have hk' : x' % 8 < 8 := Nat.mod_lt _ (by omega)
      unfold get
      rw [dite_eq_left (by rw [width_set, height_set]; exact hin'), dite_eq_left hin']
      have e1 : (b.set x y v).stride = b.stride := by simp [stride]
      have hidx : y' * (b.set x y v).stride + x' / 8 < (b.set x y v).data.size := by
        rw [size_set, e1]; exact getIdx_lt b hin'
      rw [getElem_idx (by rw [e1]) hidx]
      simp only [hs]
      rw [byteArray_getElem_set]
      by_cases hsame : y * b.stride + x / 8 = y' * b.stride + x' / 8
      · rw [ite_eq_left hsame]
        obtain ⟨hy, hc⟩ := index_inj (div8_lt_strideOf hin.1) (div8_lt_strideOf hin'.1) hsame
        rw [bitAt_setBitAt _ hk hk']
        by_cases hx : x' = x
        · subst hx; subst hy; simp [hin]
        · have : ¬ (x' % 8 = x % 8) := by omega
          rw [ite_eq_right this, ite_eq_right (by omega)]
          congr 1
          exact getElem_idx (by rw [hsame]) _
      · rw [ite_eq_right hsame]
        have : ¬ (x' = x ∧ y' = y ∧ x < b.width ∧ y < b.height) := by
          rintro ⟨rfl, rfl, -, -⟩; exact hsame rfl
        rw [ite_eq_right this]
    · rw [get_eq_false (by rw [width_set, height_set]; exact hin'), get_eq_false hin']
      by_cases h : x' = x ∧ y' = y ∧ x < b.width ∧ y < b.height
      · obtain ⟨rfl, rfl, h1, h2⟩ := h; exact absurd ⟨h1, h2⟩ hin'
      · rw [ite_eq_right h]
  · have : b.set x y v = b := by unfold set; rw [dite_eq_right hin]
    rw [this]
    have : ¬ (x' = x ∧ y' = y ∧ x < b.width ∧ y < b.height) := fun h => hin ⟨h.2.2.1, h.2.2.2⟩
    rw [ite_eq_right this]

/-- The written pixel reads back. -/
theorem get_set_self (b : Bitmap) {x y : Nat} (v : Bool) (hx : x < b.width)
    (hy : y < b.height) : (b.set x y v).get x y = v := by
  rw [get_set, ite_eq_left ⟨rfl, rfl, hx, hy⟩]

/-- Every other pixel is unchanged by `set`. -/
theorem get_set_ne (b : Bitmap) {x y x' y' : Nat} (v : Bool) (h : x' ≠ x ∨ y' ≠ y) :
    (b.set x y v).get x' y' = b.get x' y' := by
  rw [get_set, ite_eq_right]
  rintro ⟨h1, h2, -, -⟩
  cases h <;> contradiction

/-- `set` outside the bitmap changes nothing. -/
theorem set_outside (b : Bitmap) {x y : Nat} (v : Bool) (h : ¬ (x < b.width ∧ y < b.height)) :
    b.set x y v = b := by
  unfold set; rw [dite_eq_right h]

/-- Reading at signed coordinates: natural coordinates read `get`, negative ones `false`. -/
theorem getI_eq (b : Bitmap) (x y : Int) :
    b.getI x y = if 0 ≤ x ∧ 0 ≤ y then b.get x.toNat y.toNat else false := by
  unfold getI
  cases x <;> cases y <;> simp <;> omega

/-- Each bit of `byteAt` is the pixel it holds: bit `k` of byte `c` of row `y` is pixel
`(8c + k, y)`, `false` outside the bitmap. -/
theorem bitAt_byteAt (b : Bitmap) (y c : Nat) {k : Nat} (hk : k < 8) :
    bitAt (b.byteAt y c) k = b.get (8 * c + k) y := by
  have hdiv : (8 * c + k) / 8 = c := by omega
  have hmod : (8 * c + k) % 8 = k := by omega
  by_cases hin : y < b.height ∧ c < b.stride
  · have hidx : y * b.stride + c < b.data.size := by rw [b.size_eq]; exact index_lt hin.1 hin.2
    have hr : b.rowByte y c = b.data[y * b.stride + c]'hidx := by unfold rowByte; rw [dite_eq_left hin]
    unfold byteAt
    by_cases hfull : 8 * c + 8 ≤ b.width
    · rw [ite_eq_left hfull, hr]
      unfold get
      rw [dite_eq_left ⟨by omega, hin.1⟩, hmod]
      congr 1
      exact getElem_idx (by rw [hdiv]) _
    · rw [ite_eq_right hfull, bitAt_and _ _ hk, bitAt_headMask (by omega) hk, hr]
      by_cases hx : 8 * c + k < b.width
      · unfold get
        rw [dite_eq_left ⟨hx, hin.1⟩, hmod, decide_eq_true (by omega : k < b.width - 8 * c),
          Bool.and_true]
        congr 1
        exact getElem_idx (by rw [hdiv]) _
      · rw [get_eq_false (fun h => hx h.1), decide_eq_false (by omega : ¬ k < b.width - 8 * c),
          Bool.and_false]
  · have hr : b.rowByte y c = 0 := by unfold rowByte; rw [dite_eq_right hin]
    have hout : ¬ (8 * c + k < b.width ∧ y < b.height) := by
      rintro ⟨h1, h2⟩
      exact hin ⟨h2, by unfold stride strideOf; omega⟩
    rw [get_eq_false hout]
    unfold byteAt
    split
    · rw [hr, bitAt_zero]
    · rw [hr, bitAt_and _ _ hk, bitAt_zero, Bool.false_and]

/-- Inside the width, the raw `rowByte` holds the pixels as `byteAt` does. -/
theorem bitAt_rowByte (b : Bitmap) (y c : Nat) {k : Nat} (hk : k < 8)
    (hx : 8 * c + k < b.width) : bitAt (b.rowByte y c) k = b.get (8 * c + k) y := by
  rw [← bitAt_byteAt b y c hk]
  unfold byteAt
  split
  · rfl
  · rw [bitAt_and _ _ hk, bitAt_headMask (by omega) hk, decide_eq_true (by omega : k < b.width - 8 * c),
      Bool.and_true]

/-- Reading after `setByte`: the pixels of byte `c` of row `y` inside the bitmap read the
bits of `v`; every other pixel is unchanged. -/
theorem get_setByte (b : Bitmap) (y c : Nat) (v : UInt8) (x y' : Nat) :
    (b.setByte y c v).get x y' =
      if y' = y ∧ x / 8 = c ∧ x < b.width ∧ y < b.height then bitAt v (x % 8)
      else b.get x y' := by
  by_cases hin : y < b.height ∧ c < b.stride
  · have hidx : y * b.stride + c < b.data.size := by rw [b.size_eq]; exact index_lt hin.1 hin.2
    have hs : (b.setByte y c v).data = b.data.set (y * b.stride + c) v hidx := by
      unfold setByte; rw [dite_eq_left hin]
    by_cases hin' : x < b.width ∧ y' < b.height
    · unfold get
      rw [dite_eq_left (by rw [width_setByte, height_setByte]; exact hin'), dite_eq_left hin']
      have e1 : (b.setByte y c v).stride = b.stride := by simp [stride]
      have hidx' : y' * (b.setByte y c v).stride + x / 8 < (b.setByte y c v).data.size := by
        rw [size_setByte, e1]; exact getIdx_lt b hin'
      rw [getElem_idx (by rw [e1]) hidx']
      simp only [hs]
      rw [byteArray_getElem_set]
      by_cases hsame : y * b.stride + c = y' * b.stride + x / 8
      · rw [ite_eq_left hsame]
        obtain ⟨hy, hc⟩ := index_inj hin.2 (div8_lt_strideOf hin'.1) hsame
        rw [ite_eq_left ⟨hy.symm, hc.symm, hin'.1, hin.1⟩]
      · rw [ite_eq_right hsame, ite_eq_right]
        rintro ⟨h1, h2, -, -⟩
        subst h1; subst h2; exact hsame rfl
    · rw [get_eq_false (by rw [width_setByte, height_setByte]; exact hin'), get_eq_false hin',
        ite_eq_right]
      rintro ⟨rfl, -, h3, h4⟩; exact hin' ⟨h3, h4⟩
  · have : b.setByte y c v = b := by unfold setByte; rw [dite_eq_right hin]
    rw [this, ite_eq_right]
    rintro ⟨-, h2, h3, h4⟩
    exact hin ⟨h4, by rw [← h2]; exact div8_lt_strideOf h3⟩

end Bitmap

end JBIG2
