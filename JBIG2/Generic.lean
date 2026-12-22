import JBIG2.MQ
import JBIG2.Bitmap
import JBIG2.SegmentData
import JBIG2Spec.Bitmap
import JBIG2Spec.Generic

/-!
# The fast generic region decoder, MMR = 0 (T.88 6.2.5)

Plan.md §4 (C6), §5.2 "Generic regions", §6 (performance: items 1–2, packed rows, registers
in `UInt32`, uniquely owned buffers). T.88 clauses (08/2018 numbering, `docs/standard.md`):
6.2.5.2–6.2.5.4 (templates, AT pixels), 6.2.5.7 (the decoding procedure, TPGDON, USESKIP).
**Source caveat:** no T.88 text has been read in this project; the procedure is that of the
specification `JBIG2.Spec.Generic` (`JBIG2Spec/Generic.lean`), itself built from jbig2dec,
hayro-jbig2 and SerenityOS at the commits pinned in `docs/standard.md` §1.2. The register
technique (rows above held as bytes in a shift register, 8 pixels per byte load) follows
jbig2dec's `jbig2_decode_generic_template*` functions (read only, nothing copied), but the
**context bit order is the specification's** (its module doc's table), not that of
jbig2dec's optimised functions: contexts are exchanged with symbol dictionaries, so the
context values themselves must equal the spec's, not merely be a relabelling.

## Acceptance (Plan §3 rule 5)

`decode` validates with `Spec.Generic.validate` itself (on the parameters without the skip
mask, `Params.specCore`; `validate_toSpec`): it accepts exactly what the spec accepts —
every admissible AT position, the extended template, any size — and fails (`none`) exactly
where the spec does. The choice between the two paths below is made on the validated offset
list and never refuses anything.

## Paths

* **Fast path** (`nominalRow`), used when the validated offsets are exactly the nominal offsets
  of template 0, 1, 2 or 3 (`shapeOf`; the extended template at its nominal AT pixels has
  *the same offset list* as template 0, so it takes template 0's fast path). Per row: two
  `UInt32` registers `pd`, `ppd` hold the rows `y − 1`, `y − 2`, loaded one byte at a time
  with `Bitmap.byteAt` (bits beyond the width read 0), shifted left once per pixel; `ob`
  holds the pixels already decoded in row `y`. The context is
  `Shape.context sh pd ppd ob = (ob &&& m0) ||| ((pd >>> s1) &&& m1) ||| ((ppd >>> s2) &&& m2)`
  with the constants of `shape0 … shape3`. Decoded pixels are written with one `setByte`
  per 8 pixels (and one for the last, partial byte of a row). `registerLoop` carries the
  MQ interval and code as local registers, advances the column once per byte and loads
  one SKIP byte per column when enabled. `fastRow` is the per-pixel reference loop.
* **General path** (`generalRow`): the context is `contextOf b x y offs`, computed from
  `Bitmap.getI` at each validated offset in bit order — literally the spec's `contextOf` on
  the packed bitmap (`Bitmap.toSpec_getI`); each pixel is written with `Bitmap.set`. Used
  for every non-nominal AT position and for the extended template with non-nominal AT.
* **Typical prediction** (TPGDON): per row, SLTP decoded in `Template.sltpContext`, `LTP`
  toggled; a typical row is a byte copy of the row above (`copyRow`, raw `rowByte`s —
  padding bits are don't-care), or zeros for row 0. **Skip** (USESKIP): a pixel whose SKIP
  bit is set (`skipAt`, `Bitmap.get`, 0 outside) is 0 and consumes no decision.

## The register invariant (for C6, task 3.6)

In `fastRow sh skip y n x b d pd ppd ob` (pixel `x` of row `y` about to be decoded, `n`
pixels left, `x + n = GBW`), with `B` = the bitmap the spec has at that point:

* `pd`: bit `i` = `B.getI (x + 15 − i) (y − 1)` for every `x % 8 ≤ i < 32` (bits below
  `x % 8` are 0, not yet loaded); likewise `ppd` for row `y − 2`. At `x = 8c` the low byte
  is byte `c + 1` of the row, the next one byte `c`, and so on; pixels at negative `x` are
  0 because the registers start as `byteAt (c = 0) <<< 8 ||| byteAt (c = 1)`.
* `ob`: bit `i` = `B.getI (x − 1 − i) y` for every `i < 32` (0 left of the row start).
* `b` agrees with `B` everywhere except on the pixels `8 * (x / 8) … x − 1` of row `y`,
  which are pending in `ob` (written by the next `setByte`).
* Then `(sh.context pd ppd ob).toNat = Spec.Generic.contextOf B.toSpec x y offs` where
  `offs` is the nominal offset list matched by `shapeOf offs = some sh`: every mask bit
  `k` selects exactly the register bit holding offset `k` of the list (row `y−1`, offset
  `dx` sits at bit `15 − dx` of `pd`; row `y−2` likewise in `ppd`; row `y`, offset `dx` at
  bit `−dx − 1` of `ob`). `bitAt_byteAt` relates the loaded bytes to `get`.

`generalRow`, `copyRow`, `rowLoop` mirror `Spec.Generic.pixelLoop`, `copyLoop`, `rowLoop`
step for step (same recursion on the count left), with `MQ.Dec.step`/`bit` for
`Spec.MQ.decode` (C2, `JBIG2Spec/MQEquiv.lean`) and the packed bitmap for the list one
(`Bitmap.toSpec_set`, `toSpec_getI`).

## Entry points

* `decode p d` — the procedure from MQ decoder `d` (registers **and contexts** continued in
  and out, as `Spec.Generic.decode`; symbol dictionaries continue them). It allocates the
  `GBW × GBH` bitmap with `Bitmap.alloc` **unchecked**: the caller checks the size against
  `Limits` first (Plan §3 rule 3).
* `decodeRegion L hdr r` — a generic region segment's data (MMR = 0): size checked by
  `checkBitmapSize` (`Bitmap.new`'s check), fresh `2 ^ bits` contexts (E.3.7), the MQ
  decoder over the rest of `r` (`MQ.Dec.ofReader`).

Every loop is structurally recursive on a count of pixels, bytes or rows left.
-/

namespace JBIG2.Generic

open JBIG2.MQ (Dec)
open JBIG2.Spec.Generic (Template)

/-! ## Parameters and validation -/

/-- Parameters of the generic region decoding procedure with MMR = 0 (6.2.2, Table 2), as
`Spec.Generic.Params` but with a packed skip mask. -/
structure Params where
  /-- GBW, the width of the region. -/
  width : Nat
  /-- GBH, the height of the region. -/
  height : Nat
  /-- GBTEMPLATE (0–3). -/
  gbTemplate : Nat
  /-- EXTTEMPLATE (Amd 2; only with GBTEMPLATE = 0). -/
  ext : Bool := false
  /-- TPGDON, typical prediction. -/
  tpgdon : Bool := false
  /-- GBAT: the AT pixels A1, A2, … in header order. -/
  atPixels : List ATPixel
  /-- USESKIP and SKIP: `some SKIP` when USESKIP = 1. -/
  skip : Option Bitmap := none

namespace Params

/-- The spec parameters without the skip mask (what validation looks at). -/
def specCore (p : Params) : Spec.Generic.Params :=
  { width := p.width, height := p.height, gbTemplate := p.gbTemplate, ext := p.ext,
    tpgdon := p.tpgdon, atPixels := p.atPixels }

/-- The spec parameters: the skip mask through the abstraction `Bitmap.toSpec`. -/
def toSpec (p : Params) : Spec.Generic.Params :=
  { p.specCore with skip := p.skip.map Bitmap.toSpec }

/-- The parameters of a generic region data header (7.4.6) with MMR = 0. -/
def ofHeader (hdr : GenericRegionHeader) : Params :=
  { width := hdr.region.width, height := hdr.region.height, gbTemplate := hdr.flags.template,
    ext := hdr.flags.effectiveExt, tpgdon := hdr.flags.tpgdon, atPixels := hdr.atPixels }

/-- The arithmetic header selects a defined template with exactly the parsed AT
count. The extended variant is selected precisely by bit 4 on template zero. -/
theorem ofHeader_template (hdr : GenericRegionHeader) (hm : hdr.flags.mmr = false)
    (wf : hdr.flags.WF) :
    let p := ofHeader hdr
    ∃ t, Template.ofFlags p.gbTemplate p.ext = some t ∧ t.atCount = hdr.flags.atCount ∧
      (t = .ext ↔ hdr.flags.template = 0 ∧ hdr.flags.ext = true) := by
  change hdr.flags.template < 4 at wf
  have casesT : hdr.flags.template = 0 ∨ hdr.flags.template = 1 ∨
      hdr.flags.template = 2 ∨ hdr.flags.template = 3 := by omega
  rcases casesT with h | h | h | h <;> cases e : hdr.flags.ext <;>
    simp [ofHeader, GenericFlags.effectiveExt, GenericFlags.atCount, Template.ofFlags,
      Template.atCount, hm, h, e]

end Params

/-- Validation: **the spec's** `Spec.Generic.validate` (template, AT count, admissibility),
which ignores the skip mask. -/
def validate (p : Params) : Option (Template × List (Int × Int)) :=
  Spec.Generic.validate p.specCore

/-- The fast decoder validates exactly as the spec does on the abstracted parameters. -/
theorem validate_toSpec (p : Params) : Spec.Generic.validate p.toSpec = validate p := rfl

/-! ## Fast-path shapes -/

/-- The context of a fast-path pixel from the registers: `(ob &&& m0) ||| ((pd >>> s1) &&&
m1) ||| ((ppd >>> s2) &&& m2)` (see the module doc). -/
structure Shape where
  /-- Mask of the current-row bits (`ob`). -/
  m0 : UInt32
  /-- Shift of the row-above register `pd`. -/
  s1 : UInt32
  /-- Mask of the row-above bits. -/
  m1 : UInt32
  /-- Shift of the two-rows-above register `ppd`. -/
  s2 : UInt32
  /-- Mask of the two-rows-above bits (0 for template 3). -/
  m2 : UInt32
  deriving Repr, DecidableEq

/-- The context value of a fast-path pixel. -/
@[inline] def Shape.context (sh : Shape) (pd ppd ob : UInt32) : UInt32 :=
  (ob &&& sh.m0) ||| ((pd >>> sh.s1) &&& sh.m1) ||| ((ppd >>> sh.s2) &&& sh.m2)

/-- Template 0, nominal AT: row `y` offsets −1…−4 at bits 0–3, row `y−1` offsets 3…−3 at
bits 4–10 (`pd` bit `15 − dx` → `>>> 8`), row `y−2` offsets 2…−2 at bits 11–15 (`>>> 2`). -/
def shape0 : Shape := ⟨0x000F, 8, 0x07F0, 2, 0xF800⟩

/-- Template 1, nominal AT: row `y` bits 0–2, row `y−1` offsets 3…−2 at bits 3–8 (`>>> 9`),
row `y−2` offsets 2…−1 at bits 9–12 (`>>> 4`). -/
def shape1 : Shape := ⟨0x0007, 9, 0x01F8, 4, 0x1E00⟩

/-- Template 2, nominal AT: row `y` bits 0–1, row `y−1` offsets 2…−2 at bits 2–6 (`>>> 11`),
row `y−2` offsets 1…−1 at bits 7–9 (`>>> 7`). -/
def shape2 : Shape := ⟨0x0003, 11, 0x007C, 7, 0x0380⟩

/-- Template 3, nominal AT: row `y` bits 0–3, row `y−1` offsets 2…−3 at bits 4–9 (`>>> 9`);
no row `y−2`. -/
def shape3 : Shape := ⟨0x000F, 9, 0x03F0, 0, 0⟩

/-- The offsets of template `t` at its nominal AT pixels (in context bit order). -/
def nominalOffsets (t : Template) : List (Int × Int) := (t.offsets t.nominalAT).getD []

/-- The fast-path shape for a validated offset list: `some` exactly for the nominal offsets
of templates 0–3 (which include the extended template at its nominal AT pixels). -/
def shapeOf (offs : List (Int × Int)) : Option Shape :=
  if offs = nominalOffsets .t0 then some shape0
  else if offs = nominalOffsets .t1 then some shape1
  else if offs = nominalOffsets .t2 then some shape2
  else if offs = nominalOffsets .t3 then some shape3
  else none

/-! ## Pixels and contexts -/

/-- Whether SKIP marks pixel `(x, y)` (never, without USESKIP; 0 outside the mask). -/
@[inline] def skipAt (skip : Option Bitmap) (x y : Nat) : Bool :=
  match skip with
  | none => false
  | some sk => sk.get x y

/-- The context of pixel `(x, y)` read from the bitmap at the offsets, element `k` = bit `k`
(the spec's `contextOf` on the packed bitmap; 0 outside). -/
def contextOf (b : Bitmap) (x y : Nat) : List (Int × Int) → Nat
  | [] => 0
  | o :: os => (b.getI ((x : Int) + o.1) ((y : Int) + o.2)).toNat + 2 * contextOf b x y os

/-- Byte `c` of row `y − k` (`k` rows above row `y`) as a register byte; 0 above row 0, past
the row's end, and for the bits beyond the width (`Bitmap.byteAt`). -/
@[inline] def rowAbove (b : Bitmap) (y k c : Nat) : UInt32 :=
  if k ≤ y then (b.byteAt (y - k) c).toUInt32 else 0

/-- The register of row `y − k` at the start of a row: bytes 0 and 1 (`x = 0`). -/
@[inline] def rowStart (b : Bitmap) (y k : Nat) : UInt32 :=
  (rowAbove b y k 0 <<< 8) ||| rowAbove b y k 1

/-! ## Rows -/

/-- Fast path: decodes pixels `x, x+1, …` (`n` of them, to the end) of row `y` with the
registers `pd`, `ppd`, `ob` (see the module doc's invariant). Pixels are collected in `ob`
and written with one `setByte` per byte. -/
def fastRow (sh : Shape) (skip : Option Bitmap) (y : Nat) :
    (n x : Nat) → Bitmap → Dec → (pd ppd ob : UInt32) → Bitmap × Dec
  | 0, _, b, d, _, _, _ => (b, d)
  | n + 1, x, b, d, pd, ppd, ob =>
    let sk := skipAt skip x y
    let d := if sk then d else d.step (sh.context pd ppd ob).toNat
    let ob := (ob <<< 1) ||| (if sk then 0 else if d.bit then 1 else 0)
    let j := x % 8
    if n = 0 then
      (b.setByte y (x / 8) (ob <<< (7 - j).toUInt32).toUInt8, d)
    else if j = 7 then
      let c := x / 8 + 2
      let b := b.setByte y (x / 8) ob.toUInt8
      fastRow sh skip y n (x + 1) b d ((pd <<< 1) ||| rowAbove b y 1 c)
        ((ppd <<< 1) ||| rowAbove b y 2 c) ob
    else
      fastRow sh skip y n (x + 1) b d (pd <<< 1) (ppd <<< 1) ob

/-- Decode a decision with the current interval and code held in local registers.
Only an exchange changes the context array, byte position or bit counter. The
returned registers and bit supersede the corresponding fields of the decoder. -/
@[inline] def registerStep (d : Dec) (a c : UInt32) (i : Nat) : Dec × UInt32 × UInt32 × Bool :=
  let s := MQ.ctxGet d.cx i
  let e := MQ.entry s
  let qe := e >>> 16
  let mps := s &&& 1 != 0
  let a := a - qe
  let lps := c >>> 16 < qe
  let diff := c - (qe <<< 16)
  if !lps && a &&& 0x8000 != 0 then
    (d, a, diff, mps)
  else
    let swap := lps != (a < qe)
    let ns := if swap then e.toUInt8 else (e >>> 8).toUInt8
    let d := d.renormExchange i ns (if swap then !mps else mps)
      (if lps then qe else a) (if lps then c else diff)
    (d, d.a, d.c, d.bit)

/-- Nominal row using local MQ registers and one skip byte per output byte.
Specializing the load and test functions removes skip processing for unmasked rows.
A skipped pixel writes zero while retaining every MQ register, including the last bit. -/
@[specialize] def registerLoop (sh : Shape) (y : Nat) (load : Nat → UInt8)
    (test : UInt8 → UInt32 → Bool) :
    (n col : Nat) → UInt32 → UInt8 → Bitmap → Dec → (pd ppd ob a c : UInt32) → Bool → Bitmap × Dec
  | 0, _, _, _, b, d, _, _, _, a, c, bit => (b, d.fastMps a c bit)
  | n + 1, col, j, mask, b, d, pd, ppd, ob, a, c, bit =>
    let sk := test mask j
    let (d, a, c, bit) :=
      if sk then (d, a, c, bit) else registerStep d a c (sh.context pd ppd ob).toNat
    let ob := (ob <<< 1) ||| (if sk then 0 else if bit then 1 else 0)
    if n = 0 then
      (b.setByte y col (ob <<< (7 - j)).toUInt8, d.fastMps a c bit)
    else if j = 7 then
      let b := b.setByte y col ob.toUInt8
      registerLoop sh y load test n (col + 1) 0 (load (col + 1)) b d
        ((pd <<< 1) ||| rowAbove b y 1 (col + 2)) ((ppd <<< 1) ||| rowAbove b y 2 (col + 2))
        ob a c bit
    else
      registerLoop sh y load test n col (j + 1) mask b d (pd <<< 1) (ppd <<< 1) ob a c bit

/-- Nominal row without a skip mask. -/
@[inline] def registerRow (sh : Shape) (y n col : Nat) (j : UInt32) (b : Bitmap) (d : Dec)
    (pd ppd ob a c : UInt32) (bit : Bool) : Bitmap × Dec :=
  registerLoop sh y (fun _ => 0) (fun _ _ => false) n col j 0 b d pd ppd ob a c bit

/-- Dispatch the nominal row once on the presence of a skip mask. -/
def nominalRow (sh : Shape) (skip : Option Bitmap) (y n x : Nat) (b : Bitmap) (d : Dec)
    (pd ppd ob : UInt32) : Bitmap × Dec :=
  match skip with
  | none => registerRow sh y n (x / 8) (x % 8).toUInt32 b d pd ppd ob d.a d.c d.bit
  | some mask =>
    registerLoop sh y (mask.byteAt y) (fun v j => (v >>> (7 - j).toUInt8) &&& 1 != 0)
      n (x / 8) (x % 8).toUInt32 (mask.byteAt y (x / 8)) b d pd ppd ob d.a d.c d.bit

/-- General path: decodes pixels `x, x+1, …` (`n` of them) of row `y`, the context read with
`contextOf` at the offsets, each pixel written with `set` (as `Spec.Generic.pixelLoop`). -/
def generalRow (offs : List (Int × Int)) (skip : Option Bitmap) (y : Nat) :
    (n x : Nat) → Bitmap → Dec → Bitmap × Dec
  | 0, _, b, d => (b, d)
  | n + 1, x, b, d =>
    if skipAt skip x y then
      generalRow offs skip y n (x + 1) (b.set x y false) d
    else
      let d := d.step (contextOf b x y offs)
      generalRow offs skip y n (x + 1) (b.set x y d.bit) d

/-- A typical row: bytes `c, c+1, …` (`n` of them) of row `y` copied from row `y − 1`
(zeros for row 0). -/
def copyRow (y : Nat) : (n c : Nat) → Bitmap → Bitmap
  | 0, _, b => b
  | n + 1, c, b =>
    let v := if y = 0 then 0 else b.rowByte (y - 1) c
    copyRow y n (c + 1) (b.setByte y c v)

/-- Decodes rows `y, y+1, …` (`n` of them), carrying `LTP` (6.2.5.7 step 3; as
`Spec.Generic.rowLoop`): SLTP in context `sltp` when `tpgdon`, then a typical row
(`copyRow`) or a decoded one (`nominalRow` with shape `sh`, else `generalRow`). -/
def rowLoop (sltp : Nat) (offs : List (Int × Int)) (sh : Option Shape) (tpgdon : Bool)
    (skip : Option Bitmap) (w : Nat) :
    (n y : Nat) → (ltp : Bool) → Bitmap → Dec → Bitmap × Dec
  | 0, _, _, b, d => (b, d)
  | n + 1, y, ltp, b, d =>
    let d := if tpgdon then d.step sltp else d
    let ltp := if tpgdon then Bool.xor ltp d.bit else ltp
    if ltp then
      rowLoop sltp offs sh tpgdon skip w n (y + 1) ltp (copyRow y (Bitmap.strideOf w) 0 b) d
    else
      match sh with
      | some sh =>
        match nominalRow sh skip y w 0 b d (rowStart b y 1) (rowStart b y 2) 0 with
        | (b, d) => rowLoop sltp offs (some sh) tpgdon skip w n (y + 1) ltp b d
      | none =>
        match generalRow offs skip y w 0 b d with
        | (b, d) => rowLoop sltp offs none tpgdon skip w n (y + 1) ltp b d

/-! ## Entry points -/

/-- The generic region decoding procedure with MMR = 0 (6.2.5.7) from the MQ decoder `d`
(its registers and contexts are continued; contexts indexed by context value as the spec's
list). Returns GBREG and the decoder after the region, or `none` exactly when the spec's
validation fails. The bitmap is allocated **unchecked** (`Bitmap.alloc`): callers check
`GBW × GBH` against `Limits` first. -/
def decode (p : Params) (d : Dec) : Option (Bitmap × Dec) :=
  match validate p with
  | none => none
  | some (t, offs) =>
    some (rowLoop t.sltpContext offs (shapeOf offs) p.tpgdon p.skip p.width p.height 0 false
      (Bitmap.alloc p.width p.height false) d)

/-- Number of contexts of the region's template, `2 ^ bits` (0 when invalid; as
`Spec.Generic.contextCount`). -/
def contextCount (p : Params) : Nat :=
  match validate p with
  | none => 0
  | some (t, _) => t.contextCount

/-- Decodes the generic region of a segment's data with MMR = 0 (7.4.6, 6.2.5): `hdr` its
parsed data header and `r` the reader positioned at the coded data (the MQ decoder consumes
`[r.pos, r.stop)`). The size `GBW × GBH` is checked against `L` (`checkBitmapSize`, the check
of `Bitmap.new`) before allocation; contexts are `2 ^ bits` fresh ones (E.3.7). Errors:
`limitExceeded` (size), `malformed` (`a` = GBTEMPLATE, `b` = 1) when the spec's validation
fails (an inadmissible AT pixel, GBTEMPLATE/EXTTEMPLATE/AT-count mismatch), and
`unsupported` (`b` = 2) when the header says MMR = 1 — that is the MMR procedure's (task
3.7), never this one's; the caller (3.9) dispatches on the flag before calling. Returns the
bitmap and the final decoder. -/
def decodeRegion (L : Limits) (hdr : GenericRegionHeader) (r : Reader) :
    Except Error (Bitmap × Dec) := do
  if hdr.flags.mmr then
    throw { kind := .unsupported, stage := .generic, offset := r.pos, b := 2 }
  let p := Params.ofHeader hdr
  checkBitmapSize L p.width p.height .generic r.pos
  let n := contextCount p
  match decode p (Dec.ofReader r (MQ.freshContexts n)) with
  | none => throw { kind := .malformed, stage := .generic, offset := r.pos,
                    a := p.gbTemplate, b := 1 }
  | some res => pure res

/-! ## Checks -/

-- The shapes are found for the nominal offsets (extended nominal = template 0's).
#guard shapeOf (nominalOffsets .t0) == some shape0
#guard shapeOf (nominalOffsets .t1) == some shape1
#guard shapeOf (nominalOffsets .t2) == some shape2
#guard shapeOf (nominalOffsets .t3) == some shape3
#guard shapeOf (nominalOffsets .ext) == some shape0
#guard shapeOf ((Template.t2.offsets [⟨-1, -1⟩]).getD []) == none
#guard (nominalOffsets .t0).length == 16 && (nominalOffsets .t3).length == 10

end JBIG2.Generic
