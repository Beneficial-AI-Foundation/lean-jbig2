import JBIG2.MQ
import JBIG2.Bitmap
import JBIG2.SegmentData
import JBIG2.Generic
import JBIG2Spec.Bitmap
import JBIG2Spec.Refine

/-!
# The fast generic refinement region decoder (T.88 6.3)

Plan.md §4 (C8), §5.2 "Generic refinement regions", §6 (performance: packed rows, registers
in `UInt32`, uniquely owned buffers). T.88 clauses (08/2018 numbering, `docs/standard.md`):
6.3.5.3 (templates, Figures 12 and 13), 6.3.5.6 (the decoding procedure, TPGRON, Figures
14–16). **Source caveat:** no T.88 text has been read in this project; the procedure is that
of the specification `JBIG2.Spec.Refine` (`JBIG2Spec/Refine.lean`), itself built from
jbig2dec, hayro-jbig2 and SerenityOS at the commits pinned in `docs/standard.md` §1.2. The
design is that of the fast generic decoder `JBIG2.Generic` (`JBIG2/Generic.lean`). jbig2dec
has no live optimised refinement path at the pinned commit (its `template0`/`template1`
register functions are under `#if 0` and assume DX = 0); the reference registers below
handle any DX by keeping their own byte phase. The **context bit order is the
specification's** (its module doc's table): the refinement contexts are shared with text
regions and symbol dictionaries, so the context values themselves must equal the spec's.

## Acceptance (Plan §3 rule 5)

`decode` validates with `Spec.Refine.validate` itself (on the parameters with an empty
reference, `Params.specCore`, since validation never reads the reference; `validate_toSpec`
by `rfl`): it accepts exactly what the spec accepts — every admissible A1, every A2, any
size, any DX/DY — and fails (`none`) exactly where the spec does. The choice between the two
paths is made on the validated offsets and never refuses anything.

## Paths

* **Fast path** (`fastRow`), used when the validated offsets are the nominal offsets of the
  template (`shapeOf`: GRTEMPLATE 1 always; GRTEMPLATE 0 when A1 = A2 = (−1, −1)). Per row
  six `UInt32` registers: `pd` (region row `y − 1`, as `Generic.fastRow`'s `pd`, loaded with
  `Generic.rowAbove`), `ob` (the pixels already decoded in row `y`), and `rm`, `r0`, `rp`
  (reference rows `ry − 1`, `ry`, `ry + 1`, `ry = y − DY`), loaded one byte at a time with
  `refByte` (`Bitmap.byteAt` at `Int` coordinates: 0 at negative rows or bytes, past the end
  and beyond the width). The reference registers have their **own byte phase** `jr` and byte
  index `c` (the reference column is `rx = x − DX`, of any alignment): `rx = 8c + jr`. The
  context is `Shape.context sh pd ob rm r0 rp` = `(ob &&& 1) ||| ((pd >>> 13) &&& 0xE) |||
  ((rp >>> sp) &&& mp) ||| ((r0 >>> s0) &&& m0) ||| ((rm >>> sm) &&& mm)` with the constants
  of `shape0`, `shape1`. In a typical row (LTP = 1) the 3 × 3 window is the three 3-bit
  groups `(reg >>> 14) &&& 7` of `rm`, `r0`, `rp` (`window`): uniform iff the 9 bits are all
  0 or all 1 (`0x1FF`). Decoded pixels are written with one `setByte` per 8 pixels (and one
  for the last, partial byte of a row).
* **General path** (`generalRow`): the context is `contextOf b r dx dy x y offs`, computed
  from `Bitmap.getI` at each validated offset in bit order (region list then reference
  list, as one recursion: no `2 ^ k` is computed), the implicit value by `implicitAt`
  (`typicalValue` on `getI` over `Spec.Refine.window3`) — literally the spec's functions on
  the packed bitmaps (`Bitmap.toSpec_getI`); each pixel is written with `Bitmap.set`.
* **Typical prediction** (TPGRON): per row, SLTP decoded in `Template.sltpContext` (0x100 /
  0x080), `LTP` toggled; in a row with `LTP = 1` a pixel whose window is uniform takes that
  value and consumes no decision. Rows are never copied (unlike TPGDON).

## The register invariant (for C8, task 4.4)

In `fastRow sh ref ltp y ry n x jr c b d pd ob rm r0 rp` (pixel `x` of row `y` about to be
decoded, `n` pixels left, `x + n = GRW`), with `B` = the region bitmap the spec has at that
point, `F` = the reference, `rx = x − DX = 8c + jr` (`0 ≤ jr < 8`), `ry = y − DY`:

* `pd`: bit `i` = `B.getI (x + 15 − i) (y − 1)` for every `x % 8 ≤ i < 32` (bits below
  `x % 8` are 0); exactly `Generic.fastRow`'s `pd` (start `Generic.rowStart b y 1`).
* `ob`: bit `i` = `B.getI (x − 1 − i) y` for every `i < 32` (0 left of the row start).
* `rm`, `r0`, `rp`: bit `i` = `F.getI (rx + 15 − i) (ry + k)` for `k = −1, 0, 1`
  respectively, for every `jr ≤ i < 32` (bits below `jr` are 0). At the row start
  (`refStart`) the register is `(refByte (c−1) <<< 16 ||| refByte c <<< 8 ||| refByte (c+1))
  <<< jr` with `c = (−DX) / 8`, `jr = (−DX) % 8` (`Int` floor division, divisor 8 > 0);
  when `jr = 7` the next pixel shifts and ORs in byte `c + 2` (`bitAt_byteAt`, valid
  outside the bitmap, relates the loaded bytes to `get`).
* `b` agrees with `B` everywhere except on the pixels `8 * (x / 8) … x − 1` of row `y`,
  which are pending in `ob` (written by the next `setByte`).
* Then `(sh.context pd ob rm r0 rp).toNat = Spec.Refine.contextOf B F.toSpec DX DY x y offs`
  for the nominal `offs` of `shapeOf` (region offset `(dx, −1)` sits at bit `15 − dx` of
  `pd`, `(−1, 0)` at bit 0 of `ob`; reference offset `(dx, k)` at bit `15 − dx` of the
  register of row `ry + k`), and `window rm r0 rp` holds the nine pixels of
  `Spec.Refine.window3` around `(rx, ry)`, so `implicitOf ltp (window …)` is
  `Spec.Refine.implicitAt F DX DY ltp x y`.

`generalRow` and `rowLoop` mirror `Spec.Refine.pixelLoop` and `rowLoop` step for step (same
recursion on the count left), with `MQ.Dec.step`/`bit` for `Spec.MQ.decode` (C2,
`JBIG2Spec/MQEquiv.lean`) and the packed bitmaps for the list ones (`Bitmap.toSpec_set`,
`toSpec_getI`).

## Entry points

* `decode p d` — the procedure from MQ decoder `d` (registers **and contexts** continued in
  and out, as `Spec.Refine.decode`; text regions and symbol dictionaries continue them). It
  allocates the `GRW × GRH` bitmap with `Bitmap.alloc` **unchecked**: the caller checks the
  size against `Limits` first (Plan §3 rule 3). The reference is any packed bitmap (the page
  area or a referred intermediate region for a refinement segment, the symbol bitmap for a
  text region or symbol dictionary).
* `decodeRegion L hdr reference dx dy r` — a refinement region from a segment's data: size
  checked by `checkBitmapSize` (stage `refine`), fresh `2 ^ bits` contexts (13 bits for
  GRTEMPLATE 0, 10 for GRTEMPLATE 1; E.3.7), the MQ decoder over the rest of `r`.

Every loop is structurally recursive on a count of pixels or rows left.
-/

namespace JBIG2.Refine

open JBIG2.MQ (Dec)
open JBIG2.Spec.Refine (Template Offsets)

/-! ## Parameters and validation -/

/-- Parameters of the generic refinement region decoding procedure (6.3.2, Table 6), as
`Spec.Refine.Params` but with a packed reference bitmap. -/
structure Params where
  /-- GRW, the width of the region. -/
  width : Nat
  /-- GRH, the height of the region. -/
  height : Nat
  /-- GRTEMPLATE (0 or 1). -/
  grTemplate : Nat
  /-- GRREFERENCE, the reference bitmap. -/
  reference : Bitmap
  /-- GRREFERENCEDX: region pixel `x` corresponds to reference pixel `x − DX`. -/
  refDX : Int := 0
  /-- GRREFERENCEDY: region pixel `y` corresponds to reference pixel `y − DY`. -/
  refDY : Int := 0
  /-- TPGRON, typical prediction. -/
  tpgron : Bool := false
  /-- GRAT: `[A1, A2]` for GRTEMPLATE 0, empty for GRTEMPLATE 1. -/
  atPixels : List ATPixel

namespace Params

/-- The spec parameters with an empty reference (what validation looks at: it never reads
the reference). -/
def specCore (p : Params) : Spec.Refine.Params :=
  { width := p.width, height := p.height, grTemplate := p.grTemplate,
    reference := ⟨0, 0, []⟩, refDX := p.refDX, refDY := p.refDY, tpgron := p.tpgron,
    atPixels := p.atPixels }

/-- The spec parameters: the reference through the abstraction `Bitmap.toSpec`. -/
def toSpec (p : Params) : Spec.Refine.Params :=
  { p.specCore with reference := p.reference.toSpec }

/-- The parameters of a generic refinement region data header (7.4.7) with the reference
and its offsets supplied by the caller. -/
def ofHeader (hdr : RefineRegionHeader) (reference : Bitmap) (dx dy : Int) : Params :=
  { width := hdr.region.width, height := hdr.region.height,
    grTemplate := hdr.flags.template, reference, refDX := dx, refDY := dy,
    tpgron := hdr.flags.tpgron, atPixels := hdr.atPixels }

end Params

/-- Validation: **the spec's** `Spec.Refine.validate` (GRTEMPLATE, AT count, A1 causal),
which never reads the reference. -/
def validate (p : Params) : Option (Template × Offsets) :=
  Spec.Refine.validate p.specCore

/-- The fast decoder validates exactly as the spec does on the abstracted parameters. -/
theorem validate_toSpec (p : Params) : Spec.Refine.validate p.toSpec = validate p := rfl

/-! ## Fast-path shapes -/

/-- The reference part of a fast-path context: `((rp >>> sp) &&& mp) ||| ((r0 >>> s0) &&&
m0) ||| ((rm >>> sm) &&& mm)` (see the module doc); the region part is the same for both
templates. -/
structure Shape where
  /-- Shift of the reference row `ry + 1` register `rp`. -/
  sp : UInt32
  /-- Mask of the reference row `ry + 1` bits. -/
  mp : UInt32
  /-- Shift of the reference row `ry` register `r0`. -/
  s0 : UInt32
  /-- Mask of the reference row `ry` bits. -/
  m0 : UInt32
  /-- Shift of the reference row `ry − 1` register `rm`. -/
  sm : UInt32
  /-- Mask of the reference row `ry − 1` bits. -/
  mm : UInt32
  deriving Repr, DecidableEq

/-- The context value of a fast-path pixel: region bits 0–3 (`ob` bit 0 = R(−1,0); `pd`
bits 14, 15, 16 = R(1,−1), R(0,−1), R(−1,−1) moved to bits 1–3), then the reference bits. -/
@[inline] def Shape.context (sh : Shape) (pd ob rm r0 rp : UInt32) : UInt32 :=
  (ob &&& (1 : UInt32)) ||| ((pd >>> 13) &&& (0xE : UInt32)) |||
    ((rp >>> sh.sp) &&& sh.mp) |||
    ((r0 >>> sh.s0) &&& sh.m0) ||| ((rm >>> sh.sm) &&& sh.mm)

/-- GRTEMPLATE 0, nominal AT: F(1,1) F(0,1) F(−1,1) (`rp` bits 14–16) at bits 4–6, F(1,0)
F(0,0) F(−1,0) at bits 7–9, F(1,−1) F(0,−1) A2 = F(−1,−1) at bits 10–12; A1 = R(−1,−1) is
region bit 3. -/
def shape0 : Shape := ⟨10, 0x0070, 7, 0x0380, 4, 0x1C00⟩

/-- GRTEMPLATE 1: F(1,1) F(0,1) (`rp` bits 14–15) at bits 4–5, F(1,0) F(0,0) F(−1,0) at bits
6–8, F(0,−1) (`rm` bit 15) at bit 9. -/
def shape1 : Shape := ⟨10, 0x0030, 8, 0x01C0, 6, 0x0200⟩

/-- The offsets of template `t` at its nominal AT pixels. -/
def nominalOffsets (t : Template) : Offsets := (t.offsets t.nominalAT).getD default

/-- The fast-path shape for validated offsets: `some` exactly for the nominal offsets of
GRTEMPLATE 0 and 1. -/
def shapeOf (offs : Offsets) : Option Shape :=
  if offs = nominalOffsets .t0 then some shape0
  else if offs = nominalOffsets .t1 then some shape1
  else none

/-! ## Pixels, contexts, typical prediction -/

/-- Region part then reference part of the context of pixel `(x, y)`, element `k` of the
concatenated lists = bit `k` (as `Spec.Refine.contextOf`, without computing `2 ^ k`): the
region list read in `b` around `(x, y)`, then the reference list read in `r` around
`(rx, ry)`. -/
def contextList (b r : Bitmap) (x y rx ry : Int) : List (Int × Int) → List (Int × Int) → Nat
  | o :: os, refs => (b.getI (x + o.1) (y + o.2)).toNat + 2 * contextList b r x y rx ry os refs
  | [], o :: os => (r.getI (rx + o.1) (ry + o.2)).toNat + 2 * contextList b r x y rx ry [] os
  | [], [] => 0

/-- The context of pixel `(x, y)` (the spec's `contextOf` on the packed bitmaps): region `b`
read at the region offsets, reference `r` at the reference offsets around `(x − dx, y − dy)`. -/
@[inline] def contextOf (b r : Bitmap) (dx dy : Int) (x y : Nat) (offs : Offsets) : Nat :=
  contextList b r x y ((x : Int) - dx) ((y : Int) - dy) offs.region offs.reference

/-- TPGRPIX/TPGRVAL on the packed reference (as `Spec.Refine.typicalValue`). -/
def typicalValue (r : Bitmap) (rx ry : Int) : Option Bool :=
  let m := r.getI rx ry
  if Spec.Refine.window3.all (fun o => r.getI (rx + o.1) (ry + o.2) == m) then some m else none

/-- The implicit value of pixel `(x, y)` (as `Spec.Refine.implicitAt`). -/
@[inline] def implicitAt (r : Bitmap) (dx dy : Int) (ltp : Bool) (x y : Nat) : Option Bool :=
  if ltp then typicalValue r ((x : Int) - dx) ((y : Int) - dy) else none

/-- Byte `c` of reference row `row` at signed coordinates: `Bitmap.byteAt` (bits beyond the
width read 0), and 0 at a negative row or byte index. -/
@[inline] def refByte (r : Bitmap) (row c : Int) : UInt32 :=
  match row, c with
  | .ofNat row, .ofNat c => (r.byteAt row c).toUInt32
  | _, _ => 0

/-- A reference register at the start of a row: bytes `c − 1`, `c`, `c + 1` of row `row`,
shifted left by the phase `jr` (see the module doc's invariant). -/
@[inline] def refStart (r : Bitmap) (row c : Int) (jr : Nat) : UInt32 :=
  ((refByte r row (c - 1) <<< 16) ||| (refByte r row c <<< 8) ||| refByte r row (c + 1)) <<<
    jr.toUInt32

/-- The 3 × 3 typical-prediction window from the reference registers: bits 14–16 of `rm`,
`r0`, `rp` (columns `rx + 1`, `rx`, `rx − 1`) as bits 0–2, 3–5, 6–8. -/
@[inline] def window (rm r0 rp : UInt32) : UInt32 :=
  ((rm >>> 14) &&& (7 : UInt32)) ||| (((r0 >>> 14) &&& (7 : UInt32)) <<< 3) |||
    (((rp >>> 14) &&& (7 : UInt32)) <<< 6)

/-! ## Rows -/

/-- Fast path: decodes pixels `x, x+1, …` (`n` of them, to the end) of row `y` (reference
row `ry = y − DY`) with the registers of the module doc's invariant; `jr`, `c` are the
reference column's phase and byte index. In a row with `ltp`, a pixel whose window is
uniform takes its value without a decision. -/
def fastRow (sh : Shape) (ref : Bitmap) (ltp : Bool) (y : Nat) (ry : Int) :
    (n x jr : Nat) → (c : Int) → Bitmap → Dec → (pd ob rm r0 rp : UInt32) → Bitmap × Dec
  | 0, _, _, _, b, d, _, _, _, _, _ => (b, d)
  | n + 1, x, jr, c, b, d, pd, ob, rm, r0, rp =>
    let w := window rm r0 rp
    let imp := ltp && (w == 0 || w == 0x1FF)
    let d := if imp then d else d.step (sh.context pd ob rm r0 rp).toNat
    let v := if imp then w != 0 else d.bit
    let ob := (ob <<< 1) ||| (if v then 1 else 0)
    let j := x % 8
    if n = 0 then
      (b.setByte y (x / 8) (ob <<< (7 - j).toUInt32).toUInt8, d)
    else
      let b := if j = 7 then b.setByte y (x / 8) ob.toUInt8 else b
      let pd := if j = 7 then (pd <<< 1) ||| Generic.rowAbove b y 1 (x / 8 + 2) else pd <<< 1
      if jr = 7 then
        fastRow sh ref ltp y ry n (x + 1) 0 (c + 1) b d pd ob
          ((rm <<< 1) ||| refByte ref (ry - 1) (c + 2)) ((r0 <<< 1) ||| refByte ref ry (c + 2))
          ((rp <<< 1) ||| refByte ref (ry + 1) (c + 2))
      else
        fastRow sh ref ltp y ry n (x + 1) (jr + 1) c b d pd ob (rm <<< 1) (r0 <<< 1) (rp <<< 1)

/-- General path: decodes pixels `x, x+1, …` (`n` of them) of row `y`, as
`Spec.Refine.pixelLoop`: implicit pixels take their value, the others are decoded in the
context read with `contextOf`; each pixel written with `set`. -/
def generalRow (offs : Offsets) (ref : Bitmap) (dx dy : Int) (ltp : Bool) (y : Nat) :
    (n x : Nat) → Bitmap → Dec → Bitmap × Dec
  | 0, _, b, d => (b, d)
  | n + 1, x, b, d =>
    match implicitAt ref dx dy ltp x y with
    | some v => generalRow offs ref dx dy ltp y n (x + 1) (b.set x y v) d
    | none =>
      let d := d.step (contextOf b ref dx dy x y offs)
      generalRow offs ref dx dy ltp y n (x + 1) (b.set x y d.bit) d

/-- Decodes rows `y, y+1, …` (`n` of them), carrying `LTP` (6.3.5.6 step 3; as
`Spec.Refine.rowLoop`): SLTP in context `sltp` when `tpgron`, then the row through
`fastRow` with shape `sh`, else `generalRow`. -/
def rowLoop (sltp : Nat) (offs : Offsets) (sh : Option Shape) (ref : Bitmap) (dx dy : Int)
    (tpgron : Bool) (w : Nat) : (n y : Nat) → (ltp : Bool) → Bitmap → Dec → Bitmap × Dec
  | 0, _, _, b, d => (b, d)
  | n + 1, y, ltp, b, d =>
    let d := if tpgron then d.step sltp else d
    let ltp := if tpgron then Bool.xor ltp d.bit else ltp
    match sh with
    | some sh =>
      let ry := (y : Int) - dy
      let rx := -dx
      let c := rx / 8
      let jr := (rx % 8).toNat
      match fastRow sh ref ltp y ry w 0 jr c b d (Generic.rowStart b y 1) 0
          (refStart ref (ry - 1) c jr) (refStart ref ry c jr) (refStart ref (ry + 1) c jr) with
      | (b, d) => rowLoop sltp offs (some sh) ref dx dy tpgron w n (y + 1) ltp b d
    | none =>
      match generalRow offs ref dx dy ltp y w 0 b d with
      | (b, d) => rowLoop sltp offs none ref dx dy tpgron w n (y + 1) ltp b d

/-! ## Entry points -/

/-- The generic refinement region decoding procedure (6.3.5.6) from the MQ decoder `d` (its
registers and contexts are continued; contexts indexed by context value as the spec's list).
Returns GRREG and the decoder after the region, or `none` exactly when the spec's validation
fails. The bitmap is allocated **unchecked** (`Bitmap.alloc`): callers check `GRW × GRH`
against `Limits` first. -/
def decode (p : Params) (d : Dec) : Option (Bitmap × Dec) :=
  match validate p with
  | none => none
  | some (t, offs) =>
    some (rowLoop t.sltpContext offs (shapeOf offs) p.reference p.refDX p.refDY p.tpgron
      p.width p.height 0 false (Bitmap.alloc p.width p.height false) d)

/-- Number of contexts of the region's template, `2 ^ bits` (8192 or 1024; 0 when invalid;
as `Spec.Refine.contextCount`). -/
def contextCount (p : Params) : Nat :=
  match validate p with
  | none => 0
  | some (t, _) => t.contextCount

/-- Decodes a generic refinement region from a segment's data (7.4.7, 6.3): `hdr` its parsed
data header, `reference` the bitmap being refined at offsets `dx`, `dy` (supplied by the
caller: for a refinement segment the referred intermediate region or the page area), and `r`
the reader positioned at the coded data (the MQ decoder consumes `[r.pos, r.stop)`). The
size `GRW × GRH` is checked against `L` (`checkBitmapSize`, stage `refine`) before
allocation; contexts are `2 ^ bits` fresh ones (E.3.7). Errors: `limitExceeded` (size),
`malformed` (`a` = GRTEMPLATE, `b` = 1) when the spec's validation fails (an inadmissible
A1). Returns the bitmap and the final decoder. -/
def decodeRegion (L : Limits) (hdr : RefineRegionHeader) (reference : Bitmap) (dx dy : Int)
    (r : Reader) : Except Error (Bitmap × Dec) := do
  let p := Params.ofHeader hdr reference dx dy
  checkBitmapSize L p.width p.height .refine r.pos
  let n := contextCount p
  match decode p (Dec.ofReader r (MQ.freshContexts n)) with
  | none => throw { kind := .malformed, stage := .refine, offset := r.pos,
                    a := p.grTemplate, b := 1 }
  | some res => pure res

/-! ## Checks -/

-- The shapes are found for the nominal offsets only.
#guard shapeOf (nominalOffsets .t0) == some shape0
#guard shapeOf (nominalOffsets .t1) == some shape1
#guard shapeOf ((Template.t0.offsets [⟨-1, -1⟩, ⟨0, -1⟩]).getD default) == none
#guard shapeOf ((Template.t0.offsets [⟨-2, -1⟩, ⟨-1, -1⟩]).getD default) == none
-- `Int` `/` and `%` by 8 are floor division and its remainder (negative DX included).
#guard ((-1 : Int) / 8, (-1 : Int) % 8, (-9 : Int) / 8, (-9 : Int) % 8, (13 : Int) / 8) ==
  (-1, 7, -2, 7, 1)
-- The window of a uniform neighbourhood.
#guard window 0xFFFFFFFF 0xFFFFFFFF 0xFFFFFFFF == 0x1FF && window 0x1C000 0x1C000 0x1C000 == 0x1FF

end JBIG2.Refine
