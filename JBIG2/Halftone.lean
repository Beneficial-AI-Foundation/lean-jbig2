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
**Secondary-source caveat:** no T.88 text has been read in this project; the procedures are the
specifications' (`JBIG2.Spec.GrayScale`, `JBIG2Spec/GrayScale.lean`, and `JBIG2.Spec.Halftone`,
`JBIG2Spec/Halftone.lean`, read first: their module docs record the sources and every
strictness choice followed here).

## Shape: the specifications, step for step (for C10, task 6.4)

| specification | here |
|---|---|
| `Spec.GrayScale.ceilLog2`, `atPixels` | **reused** |
| `Spec.GrayScale.Params` (spec skip mask) | `GrayScale.Params` (packed skip mask; `Params.toSpec`) |
| `Spec.GrayScale.genericParams` | `GrayScale.genericParams` (`genericParams_toSpec` by `rfl`) |
| `arithPlanes gp n s cxs` (`Spec.Generic.decode`) | `arithPlanes gp o n d` (`JBIG2.Generic.decode`, one `Dec`: registers and contexts continued from plane to plane) |
| `mmrPlanes w h n bits` (`Spec.Mmr.decode`) | `mmrPlanes L w h n r` (`JBIG2.Mmr.decode`, the reader returned at the next byte) |
| `codedPlanes p data` (INITDEC + fresh contexts / bits of the data) | `codedPlanes L p r` (`Dec.ofReader r (freshContexts …)` / `r`) |
| `xorPlane w h hi lo` (`Bitmap.ofFn`) | `xorPlane hi lo` (byte XOR of the rows of `lo`, `setByte`) |
| `ungray w h hi cs` | `ungray hi cs` (same recursion) |
| `value planes.reverse x y`, `values` (lists of values) | `value planes x y` (Horner over the planes, most significant first, read per cell: no value list is built) |
| `decode p data` (= `values` of the true planes) | `decode L p r` (the true planes, most significant first) |
| `Spec.Halftone.Params`, `cellX`, `cellY`, `outside` | **reused** (pure `Int` grid arithmetic and the skip rule) |
| `skipMask p` (`Bitmap.ofFn`) | `skipMask p` (`Bitmap.set` per cell, raster order) |
| `grayParams p n` | `grayParams p n` |
| `renderRow`, `renderRows` (over the rows of GI) | `renderRow`, `renderRows` (count-down loops over `n_g`, `m_g`; the value of the cell from the planes) |
| `decode p pats data` | `decode L p pats r` |

Fast components: `JBIG2.Generic.decode` (C6), `JBIG2.Mmr.decode` (C7), `Bitmap.combine` (C5),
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
`Generic.decode`) apart from the size check inside `Mmr.decode`, like the specifications they
mirror; only `decodeRegion` is an entry point for stream data.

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
from a byte boundary (`Mmr.decode` consumes the optional EOFB and returns the reader at the
next whole byte), as `Spec.GrayScale.mmrPlanes`. -/
def mmrPlanes (L : Limits) (w h : Nat) : (n : Nat) → Reader → Except Error (List Bitmap × Reader)
  | 0, r => .ok ([], r)
  | n + 1, r =>
    match Mmr.decode L w h r with
    | .error e => .error e
    | .ok (b, r) =>
      match mmrPlanes L w h n r with
      | .error e => .error e
      | .ok (bs, r) => .ok (b :: bs, r)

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
  rows 0 lo.height lo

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

/-- HSKIP (6.6.5.1), as `Spec.Halftone.skipMask`: the `HGW × HGH` bitmap with pixel
`(n_g, m_g)` set iff the pattern of that cell lies entirely outside HTREG (`outside`, reused).
Allocated unchecked. -/
def skipMask (p : Params) : Bitmap :=
  let rec row (mg : Nat) : (ng n : Nat) → Bitmap → Bitmap
    | _, 0, b => b
    | ng, n + 1, b =>
      row mg (ng + 1) n (if outside p (cellX p mg ng) (cellY p mg ng) then b.set ng mg true else b)
  let rec rows : (mg n : Nat) → Bitmap → Bitmap
    | _, 0, b => b
    | mg, n + 1, b => rows (mg + 1) n (row mg 0 p.gridWidth b)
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

/-- Places the patterns of the `n` cells `n_g, n_g + 1, …` of grid row `m_g` into `b` (6.6.5.2),
as `Spec.Halftone.renderRow`: the cell's grey value from the true planes, its pattern combined
at `(cellX, cellY)` with HCOMBOP; fails (`malformed`, `a` = the value, `b` = 3, at `offset`)
when a value has no pattern. -/
def renderRow (p : Params) (pats : Array Bitmap) (planes : List Bitmap) (offset mg : Nat) :
    (ng n : Nat) → Bitmap → Except Error Bitmap
  | _, 0, b => .ok b
  | ng, n + 1, b =>
    let v := GrayScale.value planes ng mg
    match pats[v]? with
    | none => .error (Error.malformed .halftone offset v 3)
    | some pat =>
      renderRow p pats planes offset mg (ng + 1) n
        (Bitmap.combine b pat (cellX p mg ng) (cellY p mg ng) p.combOp)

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
unchecked apart from `Mmr.decode`'s size check: use `decodeRegion`. -/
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
