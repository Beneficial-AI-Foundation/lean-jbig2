import JBIG2Spec.GrayScale
import JBIG2Spec.PatternDict
import JBIG2Spec.CombineEquiv

/-!
# Spec: the halftone region decoding procedure (T.88 6.6)

Plan.md §4 (C10), §5.2 "Halftones". T.88 (08/2018 numbering, `docs/standard.md`): 6.6.2 (input
parameters, Table 20), 6.6.5 (decoding the halftone region), 6.6.5.1 (computing HSKIP),
6.6.5.2 (rendering the patterns), and Table 23 (the parameters passed to the grey-scale
decoding procedure of Annex C, `JBIG2Spec/GrayScale.lean`). Header fields: 7.4.5.1
(`JBIG2.HalftoneHeader`); the patterns come from the referred pattern dictionary (6.7,
`JBIG2Spec/PatternDict.lean`).

## Procedure (6.6.5)

1. Fill a bitmap HTREG of `HBW × HBH` with HDEFPIXEL.
2. If HENABLESKIP = 1, compute HSKIP (6.6.5.1, `skipMask`): an `HGW × HGH` bitmap with
   `HSKIP[n_g, m_g] = 1` iff the pattern of cell `(n_g, m_g)` would lie **entirely outside**
   HTREG: `x + HPW ≤ 0 ∨ x ≥ HBW ∨ y + HPH ≤ 0 ∨ y ≥ HBH`, `(x, y)` the cell's position below
   (the same rule, quoted, in SerenityOS `halftone_skip_pattern`; identical in jbig2dec and
   hayro `lies_outside`).
3. HBPP = ⌈log₂ HNUMPATS⌉ (`GrayScale.ceilLog2`).
4. Decode the grey-scale image GI (Annex C) with Table 23: GSMMR = HMMR, GSUSESKIP =
   HENABLESKIP, GSKIP = HSKIP, GSBPP = HBPP, GSW = HGW, GSH = HGH, GSTEMPLATE = HTEMPLATE
   (`grayParams`). The grey-scale decoder gets the whole region data (one MQ decoder with
   fresh contexts, or MMR planes).
5. For `m_g = 0 … HGH − 1`, and within it `n_g = 0 … HGW − 1` (6.6.5.2): the cell's position is
   `x = (HGX + m_g · HRY + n_g · HRX) >> 8`, `y = (HGY + m_g · HRX − n_g · HRY) >> 8`
   (`cellX`, `cellY`), and pattern `HPATS[GI[n_g, m_g]]` is combined into HTREG with its
   top-left pixel at `(x, y)` with the operator HCOMBOP; pixels falling outside HTREG are
   ignored. This is `Spec.Bitmap.combine` (T.88 8.2, the per-pixel definition C5 relates the
   fast combination to), applied cell by cell in this order (the order matters: the operators
   need not commute, and patterns may overlap).

## Choices

* **The grid in `Int`, unbounded.** HGX, HGY are signed 32-bit, HRX, HRY unsigned 16-bit, all
  8.8 fixed point; the products and sums are computed in `Int` with no wrap and `>> 8` is the
  arithmetic shift, i.e. floor division by 256 (`Int` `/` is Euclidean, which for the positive
  divisor 256 is the floor: `(-1) / 256 = -1`, checked below). jbig2dec and hayro compute in
  `int64_t`/`i64` (exact for every header value: |products| < 2⁴⁸); SerenityOS in `int` (may
  overflow for huge grids).
* **Grey value > GRAYMAX ⇒ `none`** (strict). A value `GI[n_g, m_g] ≥ HNUMPATS` has no pattern
  (possible when HNUMPATS is not a power of 2). SerenityOS errors ("Grayscale value out of
  range") and so does hayro in strict mode (`GrayScaleOutOfRange`); jbig2dec (and hayro
  lenient) **clamp** to HNUMPATS − 1 with a warning. The check applies to every cell, inside
  or outside the region, as in all three. 7.4 decides whether the page layer is lenient.
* **HNUMPATS = 0 ⇒ `none`** (SerenityOS: "Halftone segment without patterns"; a dictionary
  from `Spec.PatternDict` always has GRAYMAX + 1 ≥ 1 patterns).
* **HPW, HPH** (used by the skip rule) are parameters, set from the dictionary's HDPW, HDPH
  (`Params.ofHeader`); the placed patterns use their own size, which is the same for a
  dictionary from `Spec.PatternDict`.
* **HMMR = 1 with HTEMPLATE ≠ 0** (SerenityOS rejects; jbig2dec warns) is left to the segment
  layer (6.5); with HMMR = 1 HTEMPLATE is ignored, and so is the skip mask (see
  `JBIG2Spec/GrayScale.lean`).
* **jbig2dec and HDEFPIXEL = 1:** `jbig2_decode_halftone_region` fills HTREG with
  `memset(image->data, params->HDEFPIXEL, …)`, i.e. bytes `0x01` — only the last pixel of each
  byte is set. jbig2dec is no oracle for halftone regions with HDEFPIXEL = 1 (Annex H.1 has
  HDEFPIXEL = 0). Here HTREG is filled with HDEFPIXEL (SerenityOS `fill`, hayro `new_with`).

Loops are structural on the rows and values of GI (HGH rows of HGW values, `GrayScale.decode_dims`);
the caller checks HGW · HGH against `Limits.maxGridCells` before decoding.

**Sources** (no T.88 text read; secondary sources at the commits pinned in
`docs/standard.md` §1.2): SerenityOS `JBIG2Loader.cpp` (`halftone_region_decoding_procedure`,
quoting 6.6.5 and 6.6.5.2) and `JBIG2Shared.cpp` (`halftone_skip_pattern`, quoting 6.6.5.1),
jbig2dec `jbig2_halftone.c` (`jbig2_decode_halftone_region`), hayro-jbig2
`src/decode/halftone.rs`. Re-check against the text.
-/

namespace JBIG2.Spec.Halftone

open JBIG2.Spec (Bitmap)

/-! ## Parameters -/

/-- The parameters of the halftone region decoding procedure (6.6.2, Table 20), without the
patterns HPATS (an argument of `decode`; HNUMPATS is their number). -/
structure Params where
  /-- HBW, the width of the region. -/
  width : Nat
  /-- HBH, the height of the region. -/
  height : Nat
  /-- HMMR. -/
  mmr : Bool
  /-- HTEMPLATE (ignored when HMMR = 1). -/
  template : Nat
  /-- HENABLESKIP. -/
  enableSkip : Bool
  /-- HCOMBOP. -/
  combOp : CombOp
  /-- HDEFPIXEL. -/
  defPixel : Bool
  /-- HGW, the width of the grey-scale image (grid cells per row). -/
  gridWidth : Nat
  /-- HGH, the height of the grey-scale image (grid rows). -/
  gridHeight : Nat
  /-- HGX, the horizontal offset of the grid, 8.8 fixed point. -/
  gridX : Int
  /-- HGY, the vertical offset of the grid, 8.8 fixed point. -/
  gridY : Int
  /-- HRX, the horizontal coordinate of the grid vector, 8.8 fixed point. -/
  vecX : Nat
  /-- HRY, the vertical coordinate of the grid vector, 8.8 fixed point. -/
  vecY : Nat
  /-- HPW, the width of the patterns. -/
  patWidth : Nat
  /-- HPH, the height of the patterns. -/
  patHeight : Nat
  deriving Repr, Inhabited

/-- The parameters from a parsed halftone region header (7.4.5.1) and the header of the
referred pattern dictionary (HPW = HDPW, HPH = HDPH; Table 36). -/
def Params.ofHeader (hd : HalftoneHeader) (pd : PatternDictHeader) : Params where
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
  patWidth := pd.width
  patHeight := pd.height

/-! ## The grid (6.6.5.1, 6.6.5.2) -/

/-- `x = (HGX + m_g · HRY + n_g · HRX) >> 8` (floor division by 256 in `Int`). -/
def cellX (p : Params) (mg ng : Nat) : Int :=
  (p.gridX + (mg : Int) * p.vecY + (ng : Int) * p.vecX) / 256

/-- `y = (HGY + m_g · HRX − n_g · HRY) >> 8` (floor division by 256 in `Int`). -/
def cellY (p : Params) (mg ng : Nat) : Int :=
  (p.gridY + (mg : Int) * p.vecX - (ng : Int) * p.vecY) / 256

/-- A pattern placed at `(x, y)` lies entirely outside HTREG (6.6.5.1 step 1 a ii):
`x + HPW ≤ 0 ∨ x ≥ HBW ∨ y + HPH ≤ 0 ∨ y ≥ HBH`. -/
def outside (p : Params) (x y : Int) : Bool :=
  decide (x + p.patWidth ≤ 0) || decide (p.width ≤ x) || decide (y + p.patHeight ≤ 0) ||
    decide (p.height ≤ y)

/-- HSKIP (6.6.5.1): the `HGW × HGH` bitmap with pixel `(n_g, m_g)` set iff the pattern of that
cell lies entirely outside HTREG. -/
def skipMask (p : Params) : Bitmap :=
  Bitmap.ofFn p.gridWidth p.gridHeight fun ng mg => outside p (cellX p mg ng) (cellY p mg ng)

/-- Table 23: the parameters of the grey-scale image decoding procedure for `numPats` patterns
(GSBPP = HBPP = ⌈log₂ HNUMPATS⌉; GSKIP = HSKIP when HENABLESKIP = 1). -/
def grayParams (p : Params) (numPats : Nat) : GrayScale.Params where
  mmr := p.mmr
  skip := if p.enableSkip then some (skipMask p) else none
  bpp := GrayScale.ceilLog2 numPats
  width := p.gridWidth
  height := p.gridHeight
  template := p.template

/-! ## Rendering the patterns (6.6.5.2) -/

/-- Places the patterns of the values `vs` of grid row `m_g`, starting at column `n_g`, into
`b`; `none` when a value has no pattern (≥ HNUMPATS). -/
def renderRow (p : Params) (pats : List Bitmap) (mg : Nat) :
    (ng : Nat) → List Nat → Bitmap → Option Bitmap
  | _, [], b => some b
  | ng, v :: vs, b =>
    match pats[v]? with
    | none => none
    | some pat =>
      renderRow p pats mg (ng + 1) vs (Bitmap.combine b pat (cellX p mg ng) (cellY p mg ng) p.combOp)

/-- Places the patterns of the grid rows `rows`, starting at row `m_g`, into `b`. -/
def renderRows (p : Params) (pats : List Bitmap) : (mg : Nat) → List (List Nat) → Bitmap →
    Option Bitmap
  | _, [], b => some b
  | mg, row :: rows, b =>
    match renderRow p pats mg 0 row b with
    | none => none
    | some b => renderRows p pats (mg + 1) rows b

/-! ## Decoding (6.6.5) -/

/-- **The halftone region decoding procedure** (6.6.5): HTREG (`HBW × HBH`, `decode_dims`) from
the patterns HPATS of the referred dictionary and the region's coded grey-scale image `data`;
`none` when there are no patterns, when the grey-scale image cannot be decoded, or when a grey
value has no pattern. -/
def decode (p : Params) (pats : List Bitmap) (data : List UInt8) : Option Bitmap :=
  if pats.length = 0 then none
  else
    match GrayScale.decode (grayParams p pats.length) data with
    | none => none
    | some gi => renderRows p pats 0 gi (Bitmap.new p.width p.height p.defPixel)

/-! ## Theorems -/

/-- HSKIP is `HGW × HGH` and well formed. -/
theorem skipMask_dims (p : Params) :
    (skipMask p).width = p.gridWidth ∧ (skipMask p).height = p.gridHeight ∧ (skipMask p).WF :=
  ⟨rfl, rfl, Bitmap.wf_ofFn _ _ _⟩

/-- Placing a pattern keeps the size and yields a well-formed bitmap. -/
theorem combine_dims (b pat : Bitmap) (x y : Int) (op : CombOp) :
    (Bitmap.combine b pat x y op).width = b.width ∧
      (Bitmap.combine b pat x y op).height = b.height ∧ (Bitmap.combine b pat x y op).WF :=
  ⟨rfl, rfl, Bitmap.wf_ofFn _ _ _⟩

/-- Rendering a grid row keeps the size and well-formedness. -/
theorem renderRow_dims (p : Params) (pats : List Bitmap) (mg : Nat) :
    ∀ (ng : Nat) (vs : List Nat) (b : Bitmap) {r : Bitmap}, b.WF →
      renderRow p pats mg ng vs b = some r → r.width = b.width ∧ r.height = b.height ∧ r.WF
  | _, [], b, r, hb, h => by
    simp only [renderRow, Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, hb⟩
  | ng, v :: vs, b, r, _, h => by
    unfold renderRow at h
    split at h
    · cases h
    · rename_i pat _
      obtain ⟨h1, h2, h3⟩ := combine_dims b pat (cellX p mg ng) (cellY p mg ng) p.combOp
      obtain ⟨r1, r2, r3⟩ := renderRow_dims p pats mg (ng + 1) vs _ h3 h
      exact ⟨r1.trans h1, r2.trans h2, r3⟩

/-- Rendering grid rows keeps the size and well-formedness. -/
theorem renderRows_dims (p : Params) (pats : List Bitmap) :
    ∀ (mg : Nat) (rows : List (List Nat)) (b : Bitmap) {r : Bitmap}, b.WF →
      renderRows p pats mg rows b = some r → r.width = b.width ∧ r.height = b.height ∧ r.WF
  | _, [], b, r, hb, h => by
    simp only [renderRows, Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, hb⟩
  | mg, row :: rows, b, r, hb, h => by
    unfold renderRows at h
    split at h
    · cases h
    · rename_i b' hrow
      obtain ⟨h1, h2, h3⟩ := renderRow_dims p pats mg 0 row b hb hrow
      obtain ⟨r1, r2, r3⟩ := renderRows_dims p pats (mg + 1) rows b' h3 h
      exact ⟨r1.trans h1, r2.trans h2, r3⟩

/-- The decoded region is `HBW × HBH` and well formed. -/
theorem decode_dims {p : Params} {pats : List Bitmap} {data : List UInt8} {r : Bitmap}
    (h : decode p pats data = some r) : r.width = p.width ∧ r.height = p.height ∧ r.WF := by
  unfold decode at h
  split at h
  · cases h
  · split at h
    · cases h
    · exact renderRows_dims p pats 0 _ _ (Bitmap.wf_new _ _ _) h

/-- The skip rule says exactly "entirely outside": a cell that is not skipped has a pattern
pixel position inside HTREG in each direction. -/
theorem not_outside {p : Params} {x y : Int} (h : outside p x y = false) :
    0 < x + p.patWidth ∧ x < p.width ∧ 0 < y + p.patHeight ∧ y < p.height := by
  simp only [outside, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
  omega

/-! ## Checks -/

section Checks

-- `>> 8` is the floor: negative positions round down.
#guard ((-1 : Int) / 256, (-256 : Int) / 256, (-257 : Int) / 256, (255 : Int) / 256) ==
  (-1, -1, -2, 0)

/-- Bytes from a hex string (two digits per byte). -/
private def hex (s : String) : List UInt8 :=
  let d (c : Char) : Nat := if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10
  let rec go : List Char → List UInt8
    | a :: b :: rest => UInt8.ofNat (16 * d a + d b) :: go rest
    | _ => []
  go s.toList

/-- Decodes a pattern dictionary segment's data and a halftone region segment's data
(T.88 7.4.4, 7.4.5: the headers parsed by `JBIG2.parsePatternDictHeader` /
`JBIG2.parseHalftoneHeader`, the rest is the coded data) and returns the region as a PBM
raster. -/
private def decodeSegments (pdData htData : List UInt8) : Option (List UInt8) :=
  match parsePatternDictHeader (Reader.ofByteArray ⟨pdData.toArray⟩),
      parseHalftoneHeader (Reader.ofByteArray ⟨htData.toArray⟩) with
  | .ok (pd, r1), .ok (ht, r2) =>
    match PatternDict.decode (PatternDict.Params.ofHeader pd) (pdData.drop r1.pos) with
    | none => none
    | some pats =>
      (decode (Params.ofHeader ht pd) pats (htData.drop r2.pos)).map Bitmap.pbm
  | _, _ => none

/-- The halftone region of Annex H.1 (32 × 36 at (16, 15) on pages 1 and 2) as jbig2dec 0.20
decodes it (`jbig2dec -t pbm` of the page, rows 15–50, bytes 2–5 of each row); pages 1 and 2
code the same region (page 1 with MMR, page 2 arithmetic). -/
private def annexHRegion : List UInt8 := hex
  ("00000222026666ee00026666000000040000222226666eee0026666700000044000222266666eeee" ++
   "0266667f0000044400222266666eeeee266667ff000044460222266666eeeeef66667fff00044466" ++
   "2222666e6eeeeeff6667ffff00444666222666efeeeeefff667fffff0444666622666effeeeeffff" ++
   "67ffffff444666672666efffeeefffff7fffffff4466667f")

-- Annex H.1 page 2: segment 12 (pattern dictionary, HDMMR = 0, HDTEMPLATE = 3, 16 patterns of
-- 4 × 4) and segment 13 (immediate lossless halftone region, HMMR = 0, HTEMPLATE = 1, an 8 × 9
-- grid with HRX = 4.0, HRY = 0) — data bytes at offsets 569 and 609 of `annex-h.jbig2`.
#guard decodeSegments
  (hex "0604040000000f90716b6d99a7aa497df2e5481fdc68bc6e40bbffac")
  (hex ("0000002000000024000000100000000f0002000000080000000900000000000000000400000087cb" ++
        "821e66a414eb3c4a15faccd6f3b16f4cedbfa7bfffac")) == some annexHRegion

-- Annex H.1 page 1: segment 5 (pattern dictionary, HDMMR = 1) and segment 6 (halftone region,
-- HMMR = 1) — data bytes at offsets 245 and 302.
#guard decodeSegments
  (hex ("0104040000000f20d184611845f2f97c8f11c39e45f2f97d42850aaa84622feeec446222352a0a83" ++
        "b9dcee7780"))
  (hex ("0000002000000024000000100000000f00010000000800000009000000000000000004000000aaaa" ++
        "aaaa8008008036d5556b5ad40040042ee952d2d2d28aa54a00200223e09524b4928a4a925492d2" ++
        "4a292a4940040040")) == some annexHRegion

-- Grey value > GRAYMAX: three patterns need HBPP = 2 planes; a value 3 has no pattern.
/-- A 4 × 1 region with a horizontal grid of 2 × 1 cells (HRX = 2.0). -/
private def rowParams (cells : Nat) (gx : Int) (skip : Bool) : Params :=
  { width := 4, height := 1, mmr := false, template := 0, enableSkip := skip, combOp := .or,
    defPixel := false, gridWidth := cells, gridHeight := 1, gridX := gx, gridY := 0,
    vecX := 512, vecY := 0, patWidth := 2, patHeight := 1 }

#guard
  let p := rowParams 2 0 false
  let pats := [Bitmap.new 2 1 false, Bitmap.new 2 1 true, Bitmap.ofFn 2 1 fun x _ => x == 0]
  (renderRows p pats 0 [[2, 1]] (Bitmap.new 4 1 false)).map (·.rows) ==
      some [[true, false, true, true]] &&
    (renderRows p pats 0 [[3, 1]] (Bitmap.new 4 1 false)).isNone

-- The skip mask: cells at x = −2, 0, 2, 4 (HRX = 2.0) on a 4 × 1 region with 2 × 1 patterns.
#guard (skipMask (rowParams 4 (-512) true)).rows == [[true, false, false, true]]

end Checks

end JBIG2.Spec.Halftone
