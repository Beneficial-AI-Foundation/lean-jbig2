import JBIG2.Generic
import JBIG2.Mmr
import JBIG2.Combine
import JBIG2Spec.Halftone

/-!
# The fast grey-scale image and halftone region decoders (T.88 Annex C, 6.6)

Plan.md §4 (C10), §5.2 "Halftones", §6 (performance). T.88 (08/2018 numbering,
`docs/standard.md`): Annex C (C.2 parameters, C.5 decoding the grey-scale image, Table C.4),
6.6.2 (parameters, Table 20), 6.6.5 (the halftone region), 6.6.5.1 (HSKIP), 6.6.5.2
(rendering), Table 23, 7.4.5 (the segment data, `JBIG2.HalftoneHeader`).
See `JBIG2Spec/GrayScale.lean` and `JBIG2Spec/Halftone.lean` for the decoding procedures.
T.88 6.2.6 requires EOFB after each MMR plane of a grey-scale image.

## Shape: the specifications, step for step (for C10, task 6.4)

| specification | here |
|---|---|
| `Spec.GrayScale.ceilLog2`, `atPixels` | **reused** |
| `Spec.GrayScale.Params` (spec skip mask) | `GrayScale.Params` (packed skip mask; `Params.toSpec`) |
| `Spec.GrayScale.genericParams` | `GrayScale.genericParams` (`genericParams_toSpec` by `rfl`) |
| `arithPlanes gp n s cxs` (`Spec.Generic.decode`) | `arithPlanes gp o n d` (`JBIG2.Generic.decode`, one `Dec`: registers and contexts continued from plane to plane) |
| `mmrPlanes w h n bits` | `mmrPlanes L w h n r` (both use `Mmr.decodeTerminated`) |
| `codedPlanes p data` (INITDEC + fresh contexts / bits of the data) | `codedPlanes L p r` (`Dec.ofReader r (freshContexts …)` / `r`) |
| `xorPlane w h hi lo` (`Bitmap.ofFn`) | `xorPlane hi lo` (byte XOR of the rows of `lo`, packed byte loop) |
| `ungray w h hi cs` | `ungray hi cs` (same recursion) |
| `value planes.reverse x y`, `values` (lists of values) | `value planes x y` (Horner over the planes, most significant first, read per cell: no value list is built) |
| `decode p data` (= `values` of the true planes) | `decode L p r` (the true planes, most significant first) |
| `Spec.Halftone.Params`, `cellX`, `cellY`, `outside` | incremental 8.8 coordinates for both HSKIP and rendering |
| `skipMask p` (`Bitmap.ofFn`) | `skipMask p` (scaled bounds, `Bitmap.set` on outside cells) |
| `grayParams p n` | `grayParams p n` |
| `renderRow`, `renderRows` (over the rows of GI) | `renderRow`, `renderRows` (count-down loops over `n_g`, `m_g`; the value of the cell from the planes) |
| `decode p pats data` | `decode L p pats r` |

`renderRow_succ` recovers the original `GrayScale.value`, `cellX`, `cellY` and
`Bitmap.combine` recurrence, including its error. The renderer reads a common
byte index across the planes of a cell. When a pattern fits entirely in a
single destination byte per row, it updates that byte directly.

Fast components: `Generic.decode` (C6), `Mmr.decodeTerminated` (C7), `Bitmap.combine` (C5),
`Bitmap.alloc` for HTREG and the masks. `Except Error` fails exactly where the specifications
return `none`: an invalid HTEMPLATE (`malformed`, stage `.halftone`, `a` = template, `b` = 1;
only when GSBPP ≥ 1, as the spec: with no plane nothing is validated), an MMR error (passed
through, stage `.mmr`), HNUMPATS = 0 (`malformed`, `b` = 2), a grey value with no pattern
(`malformed`, `a` = the value, `b` = 3). Every other failure is a limit of `decodeRegion`.

## Limits (Plan §3 rule 3), all checked by `decodeRegion` before anything is allocated

* HNUMPATS ≤ `maxPatterns` (so HBPP = ⌈log₂ HNUMPATS⌉ ≤ 16 planes by default);
* HGW · HGH ≤ `maxGridCells` (product in `Nat`), and the planes and HSKIP (`HGW × HGH`
  bitmaps) by `checkBitmapSize`;
* HTREG `HBW × HBH` by `checkBitmapSize`;
* the work `HGW · HGH · (1 + HBPP + HPW · HPH)` (the skip mask, one decision per plane per
  cell, one pattern composed per cell) ≤ `maxWork`.

The decoders below (`GrayScale.decode`, `decode`) allocate **unchecked** (`Bitmap.alloc`,
`Generic.decode`) apart from the size check inside `Mmr.decodeTerminated`, like the
specifications they mirror; only `decodeRegion` is an entry point for stream data.

HPW, HPH (the skip rule's pattern size) are taken from the first pattern in `decodeRegion`:
patterns of a dictionary decoded by `PatternDict` all have the dictionary's HDPW × HDPH, which
is what `Spec.Halftone.Params.ofHeader` uses.
-/

namespace JBIG2

open JBIG2.MQ (Dec)

namespace GrayScale

/-! ## The grey-scale image (Annex C) -/

/-- The parameters of the grey-scale image decoding procedure (C.2, Table C.1), as
`Spec.GrayScale.Params` with a packed skip mask. -/
structure Params where
  /-- GSMMR. -/
  mmr : Bool
  /-- GSUSESKIP and GSKIP: `some GSKIP` when GSUSESKIP = 1 (used with GSMMR = 0 only). -/
  skip : Option Bitmap := none
  /-- GSBPP, the number of bit planes. -/
  bpp : Nat
  /-- GSW, the width of the image. -/
  width : Nat
  /-- GSH, the height of the image. -/
  height : Nat
  /-- GSTEMPLATE (ignored when GSMMR = 1). -/
  template : Nat

/-- The specification's parameters: the skip mask through `Bitmap.toSpec`. -/
def Params.toSpec (p : Params) : Spec.GrayScale.Params where
  mmr := p.mmr
  skip := p.skip.map Bitmap.toSpec
  bpp := p.bpp
  width := p.width
  height := p.height
  template := p.template

/-- Table C.4: the fast generic region parameters of a bit plane (MMR = 0 path). -/
def genericParams (p : Params) : Generic.Params where
  width := p.width
  height := p.height
  gbTemplate := p.template
  ext := false
  tpgdon := false
  atPixels := Spec.GrayScale.atPixels p.template
  skip := p.skip

/-- The fast plane parameters abstract to the specification's. -/
theorem genericParams_toSpec (p : Params) :
    (genericParams p).toSpec = Spec.GrayScale.genericParams p.toSpec := rfl

/-- Decodes `n` coded bit planes in sequence (most significant first) with the fast generic
decoder on one MQ decoder `d` (registers and contexts carried from plane to plane), as
`Spec.GrayScale.arithPlanes`. Fails (`malformed`, stage `.halftone`, at `offset`) exactly when
the plane parameters are invalid. Planes are allocated unchecked. -/
def arithPlanes (gp : Generic.Params) (offset : Nat) :
    (n : Nat) → Dec → Except Error (List Bitmap × Dec)
  | 0, d => .ok ([], d)
  | n + 1, d =>
    match Generic.decode gp d with
    | none => .error (Error.malformed .halftone offset gp.gbTemplate 1)
    | some (b, d) =>
      match arithPlanes gp offset n d with
      | .error e => .error e
      | .ok (bs, d) => .ok (b :: bs, d)

/-- Decodes `n` coded `w × h` bit planes in sequence (most significant first) with MMR, each
from a byte boundary (`Mmr.decodeTerminated` requires EOFB and returns the reader at the
next whole byte), as `Spec.GrayScale.mmrPlanes`. -/
def mmrPlanes (L : Limits) (w h : Nat) : (n : Nat) → Reader → Except Error (List Bitmap × Reader)
  | 0, r => .ok ([], r)
  | n + 1, r =>
    match Mmr.decodeTerminated L w h r with
    | .error e => .error e
    | .ok (b, r) =>
      match mmrPlanes L w h n r with
      | .error e => .error e
      | .ok (bs, r) => .ok (b :: bs, r)

private abbrev XorBuffer (size : Nat) := { d : ByteArray // d.size = size }

private def xorBytes (s : @& ByteArray) {size : Nat} (d : XorBuffer size) (i n : Nat)
    (hs : i + n ≤ s.size) (hd : i + n ≤ size) : XorBuffer size :=
  match n with
  | 0 => d
  | k + 1 =>
    have hi : i < d.val.size := by rw [d.property]; omega
    let v := d.val[i] ^^^ s[i]'(by omega)
    let out : XorBuffer size := ⟨d.val.set i v hi, (Bitmap.byteArray_size_set _ _ _ hi).trans d.property⟩
    xorBytes s out (i + 1) k (by omega) (by omega)

@[inline] private def xorRun (hi lo : Bitmap) (y c n : Nat)
    (hw : hi.stride = lo.stride) (hh : hi.height = lo.height)
    (hy : y < lo.height) (hc : c + n ≤ lo.stride) : Bitmap :=
  have hd : y * lo.stride + c + n ≤ lo.stride * lo.height := by
    rw [Nat.mul_comm lo.stride]
    have h := Nat.mul_le_mul_right lo.stride hy
    rw [Nat.succ_mul] at h
    omega
  have hs : y * lo.stride + c + n ≤ hi.data.size := by
    rw [hi.size_eq, ← Bitmap.stride, hw, hh]
    exact hd
  let out := xorBytes hi.data (size := lo.stride * lo.height) ⟨lo.data,lo.size_eq⟩
    (y * lo.stride + c) n hs hd
  ⟨lo.width,lo.height,out.val,out.property⟩

private def xorPackedRows (hi lo : Bitmap) (y n : Nat)
    (hw : hi.stride = lo.stride) (hh : hi.height = lo.height) (hy : y + n ≤ lo.height) :
    Bitmap :=
  match n with
  | 0 => lo
  | k + 1 =>
    let out := xorRun hi lo y 0 lo.stride hw hh (by omega) (by omega)
    xorPackedRows hi out (y + 1) k hw hh (by change y + 1 + k ≤ lo.height; omega)

/-- `GSPLANES[J + 1] XOR GSPLANES[J]` (C.5 step 3 b): the rows of `lo` XORed byte by byte with
those of `hi` (same size; padding bits are don't-care). -/
def xorPlane (hi lo : Bitmap) : Bitmap :=
  let s := lo.stride
  let rec row (y : Nat) : (c n : Nat) → Bitmap → Bitmap
    | _, 0, b => b
    | c, n + 1, b => row y (c + 1) n (b.setByte y c (b.rowByte y c ^^^ hi.rowByte y c))
  let rec rows : (y n : Nat) → Bitmap → Bitmap
    | _, 0, b => b
    | y, n + 1, b => rows (y + 1) n (row y 0 s b)
  if h : hi.stride = lo.stride ∧ hi.height = lo.height then
    xorPackedRows hi lo 0 lo.height h.1 h.2 (by omega)
  else rows 0 lo.height lo

private theorem xorRun_eq (hi lo : Bitmap) (y c n : Nat)
    (hw : hi.stride = lo.stride) (hh : hi.height = lo.height)
    (hy : y < lo.height) (hc : c + n ≤ lo.stride) :
    xorRun hi lo y c n hw hh hy hc = xorPlane.row hi y c n lo := by
  induction n generalizing lo c with
  | zero => rfl
  | succ n ih =>
    have h₁ : y < lo.height ∧ c < lo.stride := by omega
    have h₂ : y < hi.height ∧ c < hi.stride := by omega
    rw [xorPlane.row, ← ih _ _
        (by simpa [Bitmap.stride] using hw) (by simpa) (by simpa)
        (by simp only [Bitmap.stride, Bitmap.width_setByte]; unfold Bitmap.stride at hc; omega)]
    unfold Bitmap.rowByte
    unfold Bitmap.setByte
    simp only [dite_eq_left h₁, dite_eq_left h₂]
    unfold xorRun
    dsimp only
    simp only [xorBytes]
    simp only [Bitmap.stride, show Bitmap.strideOf hi.width = Bitmap.strideOf lo.width from hw,
      Nat.add_assoc]

private theorem xorPackedRows_eq (hi lo : Bitmap) (y n : Nat)
    (hw : hi.stride = lo.stride) (hh : hi.height = lo.height) (hy : y + n ≤ lo.height) :
    xorPackedRows hi lo y n hw hh hy = xorPlane.rows hi lo.stride y n lo := by
  induction n generalizing lo y with
  | zero => rfl
  | succ n ih =>
    rw [xorPackedRows, xorPlane.rows]
    erw [ih]
    have stride (a b : Nat) (p q) : (xorRun hi lo y a b hw hh p q).stride = lo.stride := rfl
    rw [stride, xorRun_eq]

/-- Packed XOR returns the original row loop's exact bytes, including padding. -/
theorem xorPlane_eq (hi lo : Bitmap) :
    xorPlane hi lo = xorPlane.rows hi lo.stride 0 lo.height lo := by
  unfold xorPlane
  split
  · exact xorPackedRows_eq ..
  · rfl

/-- Gray decoding (C.5 steps 1–3), as `Spec.GrayScale.ungray`: from the coded planes (most
significant first) and the true plane above (`none` for the most significant plane), the true
planes, most significant first. -/
def ungray : Option Bitmap → List Bitmap → List Bitmap
  | _, [] => []
  | none, c :: cs => c :: ungray (some c) cs
  | some hi, c :: cs =>
    let t := xorPlane hi c
    t :: ungray (some t) cs

/-- `GSVALS[x, y]` from the true planes **most significant first** (Horner:
`Σ_J GSPLANES[J][x, y] · 2^J`, C.5 step 4); the specification's `value planes.reverse x y`. -/
@[inline] def value (planes : List Bitmap) (x y : Nat) : Nat :=
  planes.foldl (fun acc pl => 2 * acc + (pl.get x y).toNat) 0

/-- The coded planes, most significant first: arithmetic (the MQ decoder over `[r.pos, r.stop)`
with fresh contexts of the plane template) or MMR (from `r`). -/
def codedPlanes (L : Limits) (p : Params) (r : Reader) : Except Error (List Bitmap) :=
  if p.mmr then
    match mmrPlanes L p.width p.height p.bpp r with
    | .error e => .error e
    | .ok (cs, _) => .ok cs
  else
    let gp := genericParams p
    match arithPlanes gp r.pos p.bpp (Dec.ofReader r (MQ.freshContexts (Generic.contextCount gp)))
    with
    | .error e => .error e
    | .ok (cs, _) => .ok cs

/-- **The grey-scale image decoding procedure** (Annex C, C.5): the GSBPP true bit planes, most
significant first; `GSVALS[x, y] = value planes x y`. The specification's
`Spec.GrayScale.decode` returns the values themselves (`values` of the same planes). -/
def decode (L : Limits) (p : Params) (r : Reader) : Except Error (List Bitmap) :=
  match codedPlanes L p r with
  | .error e => .error e
  | .ok coded => .ok (ungray none coded)

/-! ## Theorems -/

/-- `arithPlanes` decodes exactly `n` planes (as `Spec.arithPlanes_length`). -/
theorem arithPlanes_length (gp : Generic.Params) (o : Nat) :
    ∀ (n : Nat) (d : Dec) {res : List Bitmap × Dec},
      arithPlanes gp o n d = .ok res → res.1.length = n
  | 0, _, _, h => by simp only [arithPlanes, Except.ok.injEq] at h; subst h; rfl
  | n + 1, d, res, h => by
    unfold arithPlanes at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i hr
        simp only [Except.ok.injEq] at h; subst h
        simp only [List.length_cons, arithPlanes_length gp o n _ hr]

/-- `mmrPlanes` decodes exactly `n` planes (as `Spec.mmrPlanes_length`). -/
theorem mmrPlanes_length (L : Limits) (w h : Nat) :
    ∀ (n : Nat) (r : Reader) {res : List Bitmap × Reader},
      mmrPlanes L w h n r = .ok res → res.1.length = n
  | 0, _, _, hr => by simp only [mmrPlanes, Except.ok.injEq] at hr; subst hr; rfl
  | n + 1, r, res, hr => by
    unfold mmrPlanes at hr
    split at hr
    · cases hr
    · split at hr
      · cases hr
      · rename_i hm
        simp only [Except.ok.injEq] at hr; subst hr
        simp only [List.length_cons, mmrPlanes_length L w h n _ hm]

/-- Gray decoding keeps the number of planes. -/
theorem ungray_length : ∀ (hi : Option Bitmap) (cs : List Bitmap),
    (ungray hi cs).length = cs.length
  | _, [] => by simp [ungray]
  | none, c :: cs => by simp [ungray, ungray_length _ cs]
  | some _, c :: cs => by simp [ungray, ungray_length _ cs]

end GrayScale

namespace Halftone

open JBIG2.Spec.Halftone (Params cellX cellY outside)

/-! ## The halftone region (6.6.5) -/

-- Keep the coordinates in 8.8 fixed point. Comparing them with scaled bounds
-- avoids two divisions per cell, including on negative grid coordinates.
private def skipCells (mg : Nat) (left right top bottom dx dy : Int) :
    Int → Int → Nat → Nat → Bitmap → Bitmap
  | _, _, _, 0, b => b
  | x, y, ng, n + 1, b =>
    let out := decide (x < left) || decide (right ≤ x) || decide (y < top) || decide (bottom ≤ y)
    skipCells mg left right top bottom dx dy (x + dx) (y - dy) (ng + 1) n
      (if out then b.set ng mg true else b)

/-- One row of HSKIP (6.6.5.1), advancing by the unrounded grid vector. -/
def skipMask.row (p : Params) (mg ng n : Nat) (b : Bitmap) : Bitmap :=
  skipCells mg (256 - 256 * (p.patWidth : Int)) (256 * (p.width : Int))
    (256 - 256 * (p.patHeight : Int)) (256 * (p.height : Int)) p.vecX p.vecY
    (p.gridX + (mg : Int) * p.vecY + (ng : Int) * p.vecX)
    (p.gridY + (mg : Int) * p.vecX - (ng : Int) * p.vecY) ng n b

/-- The fixed-point skip test and incremental coordinates give exactly the
per-cell test in 6.6.5.1, for arbitrary grid positions and pattern sizes. -/
theorem skipMask_row_succ (p : Params) (mg ng n : Nat) (b : Bitmap) :
    skipMask.row p mg ng (n + 1) b = skipMask.row p mg (ng + 1) n
      (if outside p (cellX p mg ng) (cellY p mg ng) then b.set ng mg true else b) := by
  have scaled (x y : Int) :
      (decide (x < 256 - 256 * (p.patWidth : Int)) || decide (256 * (p.width : Int) ≤ x) ||
        decide (y < 256 - 256 * (p.patHeight : Int)) || decide (256 * (p.height : Int) ≤ y)) =
        outside p (x / 256) (y / 256) := by
    apply Bool.eq_iff_iff.mpr
    simp only [outside, Bool.or_eq_true, decide_eq_true_eq]
    omega
  rw [skipMask.row, skipCells, scaled, skipMask.row]
  simp only [cellX, cellY, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul,
    Int.add_assoc, Int.sub_sub]

/-- HSKIP (6.6.5.1), as `Spec.Halftone.skipMask`: the `HGW × HGH` bitmap with pixel
`(n_g, m_g)` set iff the pattern of that cell lies entirely outside HTREG.
Allocated unchecked. -/
def skipMask (p : Params) : Bitmap :=
  let rec rows : (mg n : Nat) → Bitmap → Bitmap
    | _, 0, b => b
    | mg, n + 1, b => rows (mg + 1) n (skipMask.row p mg 0 p.gridWidth b)
  rows 0 p.gridHeight (Bitmap.alloc p.gridWidth p.gridHeight false)

/-- Table 23: the grey-scale parameters for `numPats` patterns (GSBPP = HBPP =
⌈log₂ HNUMPATS⌉; GSKIP = HSKIP when HENABLESKIP = 1), as `Spec.Halftone.grayParams`. -/
def grayParams (p : Params) (numPats : Nat) : GrayScale.Params where
  mmr := p.mmr
  skip := if p.enableSkip then some (skipMask p) else none
  bpp := Spec.GrayScale.ceilLog2 numPats
  width := p.gridWidth
  height := p.gridHeight
  template := p.template

/-! ### Patterns fitting in one destination byte

One source byte per row, one masked update per destination row. The shift
and mask are fixed across the pattern. As in `Bitmap.combineRow`, a pattern
starting in the middle of the byte has both source indices equal to zero.
On a byte boundary the low byte shifts out, so the same duplication works.

The destination cursor advances down byte column `c`. After the last update it
may point to `size + c`. Restrict the fast path to destinations below 2³¹ bytes
so even that last increment fits a 32-bit `USize`. All other placements use
`Bitmap.combine` with its original clipping and size guarantees.
-/

private abbrev Buffer (size : Nat) := { d : ByteArray // d.size = size }

private theorem addCursor {i j : USize} (h : i.toNat + j.toNat < USize.size) :
    (i + j).toNat = i.toNat + j.toNat := by
  rw [USize.toNat_add, Nat.mod_eq_of_lt h]

private def column (op : CombOp) (s : @& ByteArray) (stride : USize) (c : Nat)
    (hc : c < stride.toNat) (shift : UInt16) (mask : UInt8) {size : Nat} (d : Buffer size)
    (i j : USize) (n : Nat) (hd : i.toNat + n * stride.toNat ≤ size + c)
    (hs : j.toNat + n ≤ s.size) (fitD : size + c < USize.size) (fitS : s.size < USize.size) :
    Buffer size :=
  match n with
  | 0 => d
  | k + 1 =>
    have hi : i.toNat < d.val.size := by rw [d.property]; rw [Nat.succ_mul] at hd; omega
    let a := s.uget j (by omega)
    let bits := ((a.toUInt16 * 256 + a.toUInt16) >>> shift).toUInt8
    let old := d.val.uget i hi
    let v := Bitmap.mergeByte old (op.combineByte old bits) mask
    let out : Buffer size := ⟨d.val.uset i v hi, (Bitmap.byteArray_size_set _ _ _ hi).trans d.property⟩
    column op s stride c hc shift mask out (i + stride) (j + 1) k
      (by rw [Nat.succ_mul] at hd; rw [addCursor (by omega)]; omega)
      (by rw [addCursor (by rw [USize.toNat_one]; omega), USize.toNat_one]; omega) fitD fitS

@[inline] private def packed (b : Bitmap) (d : Buffer (b.stride * b.height)) : Bitmap :=
  ⟨b.width, b.height, d.val, d.property⟩

private theorem aligned : ∀ a : UInt8, Bitmap.alignByte a 0 0 = Bitmap.alignByte a a 0 := by
  decide

private theorem patternByte (s : Bitmap) (hw : s.stride = 1) (j : Nat) (hj : j < s.height)
    (idx : j < s.data.size) (p r : Nat) (hp : p = 0 ∨ p = 1 ∧ r = 0) :
    Bitmap.alignByte (s.rowByte j (p - 1)) (s.rowByte j p) r =
      Bitmap.alignByte s.data[j] s.data[j] r := by
  have first : s.rowByte j 0 = s.data[j] := by
    simp [Bitmap.rowByte, hw, hj]
  rcases hp with h | ⟨h, h'⟩
  · subst p; simp [first]
  · subst p r
    have last : s.rowByte j 1 = 0 := by simp [Bitmap.rowByte, hw]
    rw [last, aligned]
    simp [first]

private theorem column_eq (op : CombOp) (s : Bitmap) (lo hi r c p : Nat)
    (hw : s.stride = 1) (hp : p = 0 ∨ p = 1 ∧ r = 0)
    (n : Nat) (b : Bitmap) (yy sy : Nat) (hc : c < b.stride)
    (i j stride : USize) (hi' : i.toNat = yy * b.stride + c) (hj : j.toNat = sy)
    (hst : stride.toNat = b.stride)
    (hd : i.toNat + n * stride.toNat ≤ b.stride * b.height + c)
    (hs : j.toNat + n ≤ s.data.size)
    (fitD : b.stride * b.height + c < USize.size) (fitS : s.data.size < USize.size) :
    packed b (column op s.data stride c (by omega) (8 - r).toUInt16 (Bitmap.colMask lo hi c)
      ⟨b.data, b.size_eq⟩ i j n hd hs fitD fitS) =
      Bitmap.combineRows op s lo hi r c p 1 b yy sy n := by
  induction n generalizing b yy sy i j with
  | zero => rfl
  | succ n ih =>
    have hd' : yy * b.stride + (n + 1) * b.stride ≤ b.stride * b.height := by
      rw [hst, hi'] at hd; omega
    have hb : yy < b.height := by
      rw [← Nat.add_mul, Nat.mul_comm b.stride] at hd'
      have := Nat.le_of_mul_le_mul_right hd' (by omega)
      omega
    have hy : sy < s.height := by
      have sz : s.data.size = s.height := by
        rw [s.size_eq, show Bitmap.strideOf s.width = 1 from hw, Nat.one_mul]
      omega
    have key := patternByte s hw sy hy (by omega) p r hp
    rw [column, Bitmap.combineRows, Bitmap.combineRow, Bitmap.combineRow, key]
    have hidx : yy * b.stride + c < b.data.size := by
      rw [b.size_eq]; exact Bitmap.index_lt hb hc
    have old : b.rowByte yy c = b.data[yy * b.stride + c] := by
      rw [Bitmap.rowByte, dite_eq_left ⟨hb, hc⟩]
    rw [old, Bitmap.setByte, dite_eq_left ⟨hb, hc⟩]
    let oldByte := b.data[yy * b.stride + c]
    let v := Bitmap.mergeByte oldByte (op.combineByte oldByte
      (Bitmap.alignByte s.data[sy] s.data[sy] r)) (Bitmap.colMask lo hi c)
    let out : Buffer (b.stride * b.height) :=
      ⟨b.data.set (yy * b.stride + c) v hidx, by rw [Bitmap.byteArray_size_set]; exact b.size_eq⟩
    have di : (i + stride).toNat = i.toNat + stride.toNat :=
      addCursor (by rw [Nat.succ_mul] at hd; omega)
    have si : (j + 1).toNat = j.toNat + 1 := by
      rw [addCursor (by rw [USize.toNat_one]; omega), USize.toNat_one]
    have step := ih (packed b out) (yy + 1) (sy + 1) hc (i + stride) (j + 1)
      (by change (i + stride).toNat = (yy + 1) * b.stride + c
          rw [di, hst, Nat.succ_mul]; omega)
      (by omega) hst
      (by change (i + stride).toNat + n * stride.toNat ≤ b.stride * b.height + c
          rw [Nat.succ_mul] at hd; omega)
      (by omega) fitD

    simp only [out, v, oldByte, ← hi', ← hj] at step ⊢
    exact step

@[inline] private def place (b s : Bitmap) (x y : Int) (op : CombOp) : Bitmap :=
  match x, y with
  | .ofNat x, .ofNat y =>
    let k := x % 8
    if h : 0 < s.width ∧ k + s.width ≤ 8 ∧ x + s.width ≤ b.width ∧
        0 < s.height ∧ y + s.height ≤ b.height ∧ b.data.size < 2 ^ 31 then
      have hc : x / 8 < b.stride := Bitmap.div8_lt_strideOf (by omega)
      have hd : y * b.stride + s.height * b.stride ≤ b.stride * b.height := by
        rw [← Nat.add_mul, Nat.mul_comm b.stride]; exact Nat.mul_le_mul_right _ (by omega)
      let shift := if k = 0 then 8 else k.toUInt16
      let mask := Bitmap.headMask (k + s.width) &&& (Bitmap.headMask k ^^^ 0xff)
      have bound : b.stride * b.height < 2 ^ 31 := by
        rw [b.size_eq] at h; exact h.2.2.2.2.2
      have ds : b.stride ≤ b.stride * b.height := Nat.le_mul_of_pos_right _ (by omega)
      have ss : s.data.size = s.height := by
        rw [s.size_eq, show Bitmap.strideOf s.width = 1 by unfold Bitmap.strideOf; omega, Nat.one_mul]
      have byh : b.height ≤ b.stride * b.height := Nat.le_mul_of_pos_left _ (by omega)
      have := USize.le_size
      let stride := USize.ofNatLT b.stride (by omega)
      let i := USize.ofNatLT (y * b.stride + x / 8) (by omega)
      packed b (column op s.data stride (x / 8) (by simpa [stride]) shift mask
        ⟨b.data, b.size_eq⟩ i 0 s.height
        (by simp only [i, stride, USize.toNat_ofNatLT]; omega)
        (by simp [ss]) (by omega) (by omega))
    else b.combine s x y op
  | x, y => b.combine s x y op

private theorem place_eq (b s : Bitmap) (x y : Int) (op : CombOp) :
    place b s x y op = b.combine s x y op := by
  cases x <;> cases y <;> try rfl
  rename_i x y
  unfold place
  dsimp only
  split
  · rename_i h
    rw [Bitmap.combine_eq]
    simp only [Int.ofNat_eq_natCast]
    conv =>
      rhs
      rw [Int.max_eq_left (by omega), Int.max_eq_left (by omega), Int.min_eq_left (by omega),
        Int.min_eq_left (by omega), ite_eq_left (by omega)]
      simp only [Int.toNat_natCast, Int.sub_self, Int.toNat_zero,
        show ((x : Int) + s.width).toNat = x + s.width by omega,
        show ((y : Int) + s.height - y).toNat = s.height by omega]
    rw [show (x + s.width - 1) / 8 + 1 - x / 8 = 1 by omega]
    let r := ((-(x : Int)) % 8).toNat
    have shift : (if x % 8 = 0 then 8 else (x % 8).toUInt16) = (8 - r).toUInt16 := by
      split
      · rw [show r = 0 by unfold r; omega]; rfl
      · rw [show 8 - r = x % 8 by unfold r; omega]
    have mask : Bitmap.colMask x (x + s.width) (x / 8) =
        Bitmap.headMask (x % 8 + s.width) &&& (Bitmap.headMask (x % 8) ^^^ 0xff) := by
      rw [Bitmap.colMask, show min (x + s.width - 8 * (x / 8)) 8 = x % 8 + s.width by omega,
        show min (x - 8 * (x / 8)) 8 = x % 8 by omega]
    rw [shift, ← mask]
    exact column_eq op s x (x + s.width) r (x / 8) _
      (by unfold Bitmap.stride Bitmap.strideOf; omega) (by unfold r; omega)
      s.height b y 0 (Bitmap.div8_lt_strideOf (by omega)) _ _ _
      (by rw [USize.toNat_ofNatLT]) (by simp) (by rw [USize.toNat_ofNatLT]) _ _ _ _
  · rfl

/-! ### Reading the grey levels

Every true plane of a decoded grid has the same dimensions. Check this once
for the row to reuse one byte index and shift across all planes of a cell.
The 32-bit accumulator fits even at the maximum dictionary size encodable in
a stream. The general reader still covers arbitrary caller-supplied planes.
-/

private def gather (i : Nat) (shift : UInt8) (ps : @& List Bitmap) (acc : UInt32)
    (ok : ∀ pl ∈ ps, i < pl.data.size) : UInt32 :=
  match ps with
  | [] => acc
  | p :: rest =>
    let bit := (p.data[i]'(ok p (by simp)) >>> shift) &&& 1
    gather i shift rest (2 * acc + bit.toUInt32) (fun pl h => ok pl (List.mem_cons_of_mem _ h))

private theorem bitValue (a : UInt8) (k : Nat) :
    ((a >>> (7 - k).toUInt8) &&& 1).toNat = (Bitmap.bitAt a k).toNat := by
  unfold Bitmap.bitAt
  generalize a >>> (7 - k).toUInt8 = u
  have h : (u &&& 1).toNat ≤ 1 := UInt8.le_iff_toNat_le.mp UInt8.and_le_right
  by_cases hz : u &&& 1 = 0
  · rw [hz]; rfl
  · have hn : (u &&& 1).toNat ≠ 0 := fun he => hz (UInt8.toNat_inj.mp he)
    rw [bne_iff_ne.mpr hz, Bool.toNat_true]; omega

private theorem gather_eq (x y w : Nat) (hx : x < w) (ps : List Bitmap) (acc : UInt32)
    (shape : ∀ p ∈ ps, p.width = w ∧ y < p.height)
    (ok : ∀ pl ∈ ps, y * Bitmap.strideOf w + x / 8 < pl.data.size)
    (k : Nat) (hk : k + ps.length ≤ 32) (ha : acc.toNat < 2 ^ k) :
    (gather (y * Bitmap.strideOf w + x / 8) (7 - x % 8).toUInt8 ps acc ok).toNat =
      ps.foldl (fun a pl => 2 * a + (pl.get x y).toNat) acc.toNat := by
  induction ps generalizing k acc with
  | nil => rfl
  | cons p ps ih =>
    have hp := shape p (by simp)
    have hp' : x < p.width ∧ y < p.height := ⟨by omega, hp.2⟩
    have hi : y * Bitmap.strideOf w + x / 8 < p.data.size := ok p (by simp)
    let bit := (p.data[y * Bitmap.strideOf w + x / 8] >>> (7 - x % 8).toUInt8) &&& 1
    have hb : bit.toNat = (p.get x y).toNat := by
      unfold bit
      rw [bitValue, Bitmap.get, dite_eq_left hp']
      simp only [Bitmap.stride, hp.1]
    simp only [List.length_cons] at hk
    have next : 2 * acc.toNat + bit.toNat < 2 ^ (k + 1) := by
      rw [Nat.pow_succ, hb]; cases p.get x y <;> simp only [Bool.toNat_true, Bool.toNat_false] <;> omega
    have bound : 2 ^ (k + 1) ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) (by omega)
    have step : (2 * acc + bit.toUInt32).toNat = 2 * acc.toNat + bit.toNat := by
      rw [UInt32.toNat_add, UInt32.toNat_mul, UInt8.toNat_toUInt32,
        show (2 : UInt32).toNat = 2 by rfl, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [gather, List.foldl_cons, ih _ (fun pl h => shape pl (List.mem_cons_of_mem _ h))
      _ (k + 1) (by omega) (by rw [step]; exact next), step, hb]

private def sameRow (ps : List Bitmap) (w y : Nat) : Bool :=
  ps.all (fun p => p.width == w && decide (y < p.height))

private theorem sameRow_shape {ps : List Bitmap} {w y : Nat} (h : sameRow ps w y) :
    ∀ p ∈ ps, p.width = w ∧ y < p.height := by
  simpa [sameRow, List.all_eq_true] using h

@[inline] private def readLevel (ps : @& List Bitmap) (w y start x : Nat)
    (h : sameRow ps w y) (hs : start = y * Bitmap.strideOf w) : Nat :=
  if hx : x < w then
    have ok : ∀ pl ∈ ps, start + x / 8 < pl.data.size := by
      intro pl hp
      obtain ⟨hw, hy⟩ := sameRow_shape h pl hp
      rw [hs, pl.size_eq, hw]
      exact Bitmap.index_lt hy (Bitmap.div8_lt_strideOf hx)
    (gather (start + x / 8) (7 - x % 8).toUInt8 ps 0 ok).toNat
  else GrayScale.value ps x y

private theorem readLevel_eq (ps : List Bitmap) (w y x : Nat)
    (h : sameRow ps w y) (hn : ps.length ≤ 32) :
    readLevel ps w y (y * Bitmap.strideOf w) x h rfl = GrayScale.value ps x y := by
  unfold readLevel
  split
  · rename_i hx
    exact gather_eq x y w hx ps 0 (sameRow_shape h) _ 0 (by omega) (by decide)
  · rfl

-- Carry the unrounded 8.8 coordinates. Rounding before adding the vector
-- would accumulate drift on fractional or rotated grids.
@[specialize] private def cells (op : CombOp) (dx dy : Int) (pats : @& Array Bitmap)
    (level : Nat → Nat) (offset : Nat) (x y : Int) (ng n : Nat)
    (b : Bitmap) : Except Error Bitmap :=
  match n with
  | 0 => .ok b
  | k + 1 =>
    let v := level ng
    if h : v < pats.size then
      cells op dx dy pats level offset (x + dx) (y - dy) (ng + 1) k
        (place b pats[v] (x / 256) (y / 256) op)
    else .error (Error.malformed .halftone offset v 3)

/-- Places the patterns of the `n` cells `n_g, n_g + 1, …` of grid row `m_g` into `b` (6.6.5.2),
as `Spec.Halftone.renderRow`: the cell's grey value from the true planes, its pattern combined
at `(cellX, cellY)` with HCOMBOP. Fails at the first value with no pattern. -/
def renderRow (p : Params) (pats : Array Bitmap) (planes : List Bitmap) (offset mg ng n : Nat)
    (b : Bitmap) : Except Error Bitmap :=
  if n = 0 then .ok b else
  let x := p.gridX + (mg : Int) * p.vecY + (ng : Int) * p.vecX
  let y := p.gridY + (mg : Int) * p.vecX - (ng : Int) * p.vecY
  if h : sameRow planes p.gridWidth mg ∧ planes.length ≤ 32 then
    let start := mg * Bitmap.strideOf p.gridWidth
    cells p.combOp p.vecX p.vecY pats
      (fun col => readLevel planes p.gridWidth mg start col h.1 rfl) offset x y ng n b
  else
    cells p.combOp p.vecX p.vecY pats (fun col => GrayScale.value planes col mg) offset x y ng n b

private theorem renderRow_cells (p : Params) (pats : Array Bitmap) (planes : List Bitmap)
    (offset mg ng n : Nat) (b : Bitmap) :
    renderRow p pats planes offset mg ng n b =
      cells p.combOp p.vecX p.vecY pats (fun col => GrayScale.value planes col mg) offset
        (p.gridX + (mg : Int) * p.vecY + (ng : Int) * p.vecX)
        (p.gridY + (mg : Int) * p.vecX - (ng : Int) * p.vecY) ng n b := by
  unfold renderRow
  split
  · subst n; rfl
  dsimp only
  split
  · rename_i h
    rw [show (fun col => readLevel planes p.gridWidth mg (mg * Bitmap.strideOf p.gridWidth)
         col h.1 rfl) = (fun col => GrayScale.value planes col mg) from
           funext (fun col => readLevel_eq _ _ _ col h.1 h.2)]
  · rfl

/-- One grid cell is exactly the original pattern lookup and general composition,
including the malformed-value failure and signed coordinate rounding. -/
theorem renderRow_succ (p : Params) (pats : Array Bitmap) (planes : List Bitmap)
    (offset mg ng n : Nat) (b : Bitmap) :
    renderRow p pats planes offset mg ng (n + 1) b =
    match pats[GrayScale.value planes ng mg]? with
    | none => .error (Error.malformed .halftone offset (GrayScale.value planes ng mg) 3)
    | some pat =>
      renderRow p pats planes offset mg (ng + 1) n
        (b.combine pat (cellX p mg ng) (cellY p mg ng) p.combOp) := by
  simp only [renderRow_cells]
  rw [cells]
  split
  · rename_i h
    rw [Array.getElem?_eq_getElem h, place_eq]
    simp only [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul, Int.add_assoc,
      Int.sub_sub, cellX, cellY]
  · rename_i h
    rw [Array.getElem?_eq_none (by omega)]

/-- Places the patterns of the `n` grid rows `m_g, m_g + 1, …` (each of HGW cells) into `b`, as
`Spec.Halftone.renderRows`. -/
def renderRows (p : Params) (pats : Array Bitmap) (planes : List Bitmap) (offset : Nat) :
    (mg n : Nat) → Bitmap → Except Error Bitmap
  | _, 0, b => .ok b
  | mg, n + 1, b =>
    match renderRow p pats planes offset mg 0 p.gridWidth b with
    | .error e => .error e
    | .ok b => renderRows p pats planes offset (mg + 1) n b

/-- **The halftone region decoding procedure** (6.6.5), the specification's
`Spec.Halftone.decode` step for step: HTREG (`HBW × HBH`, filled with HDEFPIXEL) from the
patterns HPATS and the coded grey-scale image at `r` (the whole region data). Allocates
unchecked apart from `Mmr.decodeTerminated`'s size check: use `decodeRegion`. -/
def decode (L : Limits) (p : Params) (pats : Array Bitmap) (r : Reader) : Except Error Bitmap :=
  if pats.size = 0 then .error (Error.malformed .halftone r.pos 0 2)
  else
    match GrayScale.decode L (grayParams p pats.size) r with
    | .error e => .error e
    | .ok planes =>
      renderRows p pats planes r.pos 0 p.gridHeight (Bitmap.alloc p.width p.height p.defPixel)

/-- The halftone parameters of a parsed region header (7.4.5.1) with the pattern size HPW × HPH
(`Spec.Halftone.Params.ofHeader` with the dictionary's HDPW, HDPH). -/
def paramsOf (hd : HalftoneHeader) (pw ph : Nat) : Params where
  width := hd.region.width
  height := hd.region.height
  mmr := hd.flags.mmr
  template := hd.flags.template
  enableSkip := hd.flags.enableSkip
  combOp := hd.flags.combOp
  defPixel := hd.flags.defPixel
  gridWidth := hd.gridWidth
  gridHeight := hd.gridHeight
  gridX := hd.gridX
  gridY := hd.gridY
  vecX := hd.vecX
  vecY := hd.vecY
  patWidth := pw
  patHeight := ph

/-- `paramsOf` with the dictionary's pattern size is the specification's `Params.ofHeader`. -/
theorem paramsOf_eq (hd : HalftoneHeader) (pd : PatternDictHeader) :
    paramsOf hd pd.width pd.height = Params.ofHeader hd pd := rfl

/-- The work bound of a halftone region (`Limits.maxWork` units): per grid cell, its skip
bit, one decision per plane and the `HPW · HPH` pixels of its pattern. -/
def work (p : Params) (numPats : Nat) : Nat :=
  p.gridWidth * p.gridHeight * (1 + Spec.GrayScale.ceilLog2 numPats + p.patWidth * p.patHeight)

/-- Decodes a halftone region segment's data: `hdr` its parsed header (7.4.5.1), `pats` the
patterns of the referred pattern dictionary (HPW × HPH taken from the first), `r` the reader at
the coded grey-scale image (7.4.5.2). Checks first, before any allocation (module doc):
HGW · HGH ≤ `maxGridCells`, HNUMPATS ≥ 1 (`malformed`, `b` = 2), HNUMPATS ≤ `maxPatterns`,
the grid bitmaps (`HGW × HGH`) and HTREG (`HBW × HBH`) by `checkBitmapSize`, the work
(`work`) ≤ `maxWork`; then `decode`. Returns HTREG. -/
def decodeRegion (L : Limits) (hdr : HalftoneHeader) (pats : Array Bitmap) (r : Reader) :
    Except Error Bitmap := do
  L.check .gridCells (hdr.gridWidth * hdr.gridHeight) .halftone r.pos
  match pats[0]? with
  | none => throw (Error.malformed .halftone r.pos 0 2)
  | some pat0 =>
    let p := paramsOf hdr pat0.width pat0.height
    L.check .patterns pats.size .halftone r.pos
    checkBitmapSize L p.gridWidth p.gridHeight .halftone r.pos
    checkBitmapSize L p.width p.height .halftone r.pos
    L.check .work (work p pats.size) .halftone r.pos
    decode L p pats r

/-! ## Checks -/

-- Gray decoding of the values 0 … 7 in one row (the spec's check): coded planes 00001111,
-- 00111100, 01100110 (most significant first).
#guard
  let pl (s : String) : Bitmap := (List.range 8).foldl (fun b x =>
    b.set x 0 (s.toList.getD x '.' == '#')) (Bitmap.alloc 8 1 false)
  let planes := GrayScale.ungray none [pl "....####", pl "..####..", pl ".##..##."]
  (List.range 8).map (fun x => GrayScale.value planes x 0) == [0, 1, 2, 3, 4, 5, 6, 7]

-- The skip mask: cells at x = −2, 0, 2, 4 (HRX = 2.0) on a 4 × 1 region with 2 × 1 patterns.
#guard
  let p : Params :=
    { width := 4, height := 1, mmr := false, template := 0, enableSkip := true, combOp := .or,
      defPixel := false, gridWidth := 4, gridHeight := 1, gridX := -512, gridY := 0,
      vecX := 512, vecY := 0, patWidth := 2, patHeight := 1 }
  (List.range 4).map (fun x => (skipMask p).get x 0) == [true, false, false, true]

end Halftone

end JBIG2
