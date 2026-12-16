import JBIG2Spec.Halftone
import JBIG2Encode.Generic
import JBIG2Encode.Mmr
import JBIG2Encode.SegmentData

/-!
# Reference encoders: pattern dictionaries, grey-scale images and halftone regions

Plan.md §4 (C10), §5.2 "Halftones", §5.3 (reference encoders: tests, generated streams and
proofs only). T.88 (08/2018 numbering, `docs/standard.md`): 6.7.5 and Table 27 (pattern
dictionary), Annex C (C.5, Table C.4: grey-scale image), 6.6.5 and Table 23 (halftone region),
7.4.4.1 / 7.4.5.1 (data headers). Each encoder writes exactly what the corresponding
specification decoder reads (`JBIG2Spec/PatternDict.lean`, `JBIG2Spec/GrayScale.lean`,
`JBIG2Spec/Halftone.lean`); it generalises the setup of `JBIG2Spec/Halftone/Checks.lean`.
Secondary-source caveat: see those module docs.

* **Pattern dictionary** (`encodePatternDict`): the patterns side by side form the collective
  bitmap (`collectiveOf`, width `HDPW · (GRAYMAX + 1)`); it is coded with the generic encoder
  under Table 27's parameters (`Spec.PatternDict.genericParams`, A1 = (−HDPW, 0) for every
  HDPW, also above 128) or, with HDMMR = 1, as one MMR bitmap ending with EOFB.
* **Grey-scale image** (`encodeGrayScale`): each value `v` is Gray-coded,
  `gray v = v XOR (v >> 1)`; coded plane `j` is bit `j` of the Gray codes (`codedPlane`), so
  that `bit j (v) = coded j XOR bit (j + 1) (v)` — exactly what the spec's `ungray` undoes. The
  planes are written most significant first: arithmetic — the `(context, decision)` pairs of
  all planes in sequence on **one** MQ stream from **one** fresh context list (the decoder
  carries both across planes); MMR — each plane its own byte-aligned MMR bitmap with EOFB.
  With a skip mask (arithmetic only), skipped values must be 0 (`zeroSkipped`).
* **Halftone region** (`encodeHalftone`): the grey-scale image of the grid with Table 23's
  parameters (`Spec.Halftone.grayParams`), skipped cells set to 0 when HENABLESKIP = 1.
  `halftoneOf` chooses, per grid cell, the pattern closest (Hamming distance over the
  pattern's area, ties to the lower index) to a target bitmap at the cell's position.
* **Segment data** (`patternDictData`, `halftoneData`): the data header
  (`serPatternDictHeader`, `serHalftoneHeader`) followed by the coded data.

The round trips are `#guard`s below; the proofs are in `JBIG2Spec/HalftoneRoundTrip.lean`.
-/

namespace JBIG2.Encode.Halftone

open JBIG2.Spec (Bitmap)

/-! ## Pattern dictionaries (6.7.5) -/

/-- The empty bitmap used as the default of list lookups. -/
def emptyBitmap : Spec.Bitmap := Spec.Bitmap.new 0 0 false

/-- The collective bitmap `B_HDC`: pattern `g` occupies columns `HDPW · g … HDPW · (g + 1) − 1`
(missing patterns read 0). -/
def collectiveOf (p : Spec.PatternDict.Params) (pats : List Spec.Bitmap) : Spec.Bitmap :=
  Spec.Bitmap.ofFn p.collectiveWidth p.height fun x y =>
    (pats.getD (x / p.width) emptyBitmap).get (x % p.width) y

/-- **Pattern dictionary data** (7.4.4.2): the collective bitmap of `pats` coded with Table 27's
generic parameters (HDMMR = 0) or as MMR with EOFB (HDMMR = 1). `pats` should be GRAYMAX + 1
patterns of `HDPW × HDPH`. -/
def encodePatternDict (p : Spec.PatternDict.Params) (pats : List Spec.Bitmap) : List UInt8 :=
  if p.mmr then Encode.Mmr.encodeBytes (collectiveOf p pats) true
  else Encode.Generic.encodeBytes (Spec.PatternDict.genericParams p) (collectiveOf p pats)

/-! ## Grey-scale images (Annex C) -/

/-- The Gray code `v XOR (v >> 1)`. -/
def gray (v : Nat) : Nat := v ^^^ (v >>> 1)

/-- Value `GSVALS[x, y]` of an image given as rows (0 outside). -/
def cell (vals : List (List Nat)) (x y : Nat) : Nat := (vals.getD y []).getD x 0

/-- Coded bit plane `j` of a `w × h` image: bit `j` of the Gray codes. -/
def codedPlane (w h : Nat) (vals : List (List Nat)) (j : Nat) : Spec.Bitmap :=
  Spec.Bitmap.ofFn w h fun x y => (gray (cell vals x y)).testBit j

/-- The GSBPP coded planes, most significant first (the decoder's order). -/
def codedPlanes (p : Spec.GrayScale.Params) (vals : List (List Nat)) : List Spec.Bitmap :=
  (List.range p.bpp).reverse.map (codedPlane p.width p.height vals)

/-- The image with every value marked by the skip mask (arithmetic coding only) set to 0, as
the decoder reconstructs it: `GSH` rows of `GSW` values. -/
def zeroSkipped (p : Spec.GrayScale.Params) (vals : List (List Nat)) : List (List Nat) :=
  (List.range p.height).map fun y => (List.range p.width).map fun x =>
    if !p.mmr && Spec.Generic.skipAt p.skip x y then 0 else cell vals x y

/-- **Grey-scale image data** (C.5): the coded planes, most significant first — arithmetic on
one MQ stream and one fresh context list of the plane template (T.88 `FLUSH`), or one MMR
bitmap with EOFB per plane. Values should be below `2 ^ GSBPP` and 0 where skipped. -/
def encodeGrayScale (p : Spec.GrayScale.Params) (vals : List (List Nat)) : List UInt8 :=
  let planes := codedPlanes p vals
  if p.mmr then planes.flatMap fun pl => Encode.Mmr.encodeBytes pl true
  else
    let gp := Spec.GrayScale.genericParams p
    Encode.MQ.encodeFresh (Spec.Generic.contextCount gp) (planes.flatMap (Encode.Generic.encode gp))

/-! ## Halftone regions (6.6.5) -/

/-- The grey-scale image of a halftone region as the decoder reads it: `HGH` rows of `HGW`
values, with skipped cells (HENABLESKIP = 1, HMMR = 0) set to 0. -/
def gridValues (p : Spec.Halftone.Params) (numPats : Nat) (vals : List (List Nat)) :
    List (List Nat) :=
  zeroSkipped (Spec.Halftone.grayParams p numPats) vals

/-- **Halftone region data** (7.4.5.2): the grid's grey-scale image (`gridValues`) coded with
Table 23's parameters for the patterns `pats`. -/
def encodeHalftone (p : Spec.Halftone.Params) (pats : List Spec.Bitmap) (vals : List (List Nat)) :
    List UInt8 :=
  let gp := Spec.Halftone.grayParams p pats.length
  encodeGrayScale gp (zeroSkipped gp vals)

/-- A bitmap as an array of row arrays (constant-time lookups for `halftoneOf`). -/
def toArrays (b : Spec.Bitmap) : Array (Array Bool) :=
  (b.rows.map List.toArray).toArray

/-- Pixel `(x, y)` of a bitmap in array form at signed coordinates (0 outside). -/
def getA (a : Array (Array Bool)) (x y : Int) : Bool :=
  if x < 0 ∨ y < 0 then false else (a.getD y.toNat #[]).getD x.toNat false

/-- The number of pixels where pattern `pat` (array form, `pw × ph`) differs from the target
at `(x, y)`. -/
def mismatch (target pat : Array (Array Bool)) (pw ph : Nat) (x y : Int) : Nat :=
  (List.range ph).foldl (fun acc (j : Nat) => (List.range pw).foldl (fun acc (i : Nat) =>
    if getA pat i j == getA target (x + i) (y + j) then acc else acc + 1) acc) 0

/-- The index of the pattern with the least mismatch (the first on ties; 0 without patterns). -/
def bestPattern (target : Array (Array Bool)) (pats : List (Array (Array Bool))) (pw ph : Nat)
    (x y : Int) : Nat :=
  (pats.zipIdx.foldl (fun (best : Option (Nat × Nat)) (pat, g) =>
    let m := mismatch target pat pw ph x y
    match best with
    | some (_, bm) => if m < bm then some (g, m) else best
    | none => some (g, m)) none).elim 0 (·.1)

/-- **Halftoning helper for generators**: for each grid cell (HGH rows of HGW values) the index
of the pattern that best matches `target` at the cell's position (`Spec.Halftone.cellX`,
`cellY`); 0 for cells the skip rule drops (HENABLESKIP = 1). -/
def halftoneOf (p : Spec.Halftone.Params) (pats : List Spec.Bitmap) (target : Spec.Bitmap) :
    List (List Nat) :=
  let ta := toArrays target
  let pa := pats.map toArrays
  (List.range p.gridHeight).map fun mg => (List.range p.gridWidth).map fun ng =>
    let x := Spec.Halftone.cellX p mg ng
    let y := Spec.Halftone.cellY p mg ng
    if p.enableSkip && Spec.Halftone.outside p x y then 0
    else bestPattern ta pa p.patWidth p.patHeight x y

/-! ## Segment data (7.4.4, 7.4.5) -/

/-- Pattern dictionary segment data: header (7.4.4.1) then the coded collective bitmap. -/
def patternDictData (hd : PatternDictHeader) (pats : List Spec.Bitmap) : List UInt8 :=
  serPatternDictHeader hd ++ encodePatternDict (Spec.PatternDict.Params.ofHeader hd) pats

/-- Halftone region segment data: header (7.4.5.1) then the coded grey-scale image, for the
patterns `pats` of the referred dictionary with header `pd` (HPW = HDPW, HPH = HDPH). -/
def halftoneData (hd : HalftoneHeader) (pd : PatternDictHeader) (pats : List Spec.Bitmap)
    (vals : List (List Nat)) : List UInt8 :=
  serHalftoneHeader hd ++ encodeHalftone (Spec.Halftone.Params.ofHeader hd pd) pats vals

/-! ## Checks: encode, then decode with the specification -/

section Checks

/-- A linear congruential generator step. -/
private def lcg (x : Nat) : Nat := (x * 1103515245 + 12345) % 0x80000000

/-- `n` pseudo-random numbers below `m` from `seed`. -/
private def randoms (n m seed : Nat) : List Nat :=
  ((List.range n).foldl (fun (acc : List Nat × Nat) _ =>
    let x := lcg acc.2
    (x / 65536 % m :: acc.1, x)) ([], seed)).1.reverse

/-- A `w × h` image of values below `m`. -/
private def randomImage (w h m seed : Nat) : List (List Nat) :=
  let vs := randoms (w * h) m seed
  (List.range h).map fun y => (List.range w).map fun x => vs.getD (y * w + x) 0

/-- `n` random `w × h` patterns. -/
private def randomPatterns (n w h seed : Nat) : List Spec.Bitmap :=
  (List.range n).map fun g =>
    let vs := randoms (w * h) 3 (seed + 7 * g)
    Spec.Bitmap.ofFn w h fun x y => vs.getD (y * w + x) 0 == 0

/-- Pattern dictionary round trip on random patterns. -/
private def dictRT (p : Spec.PatternDict.Params) (seed : Nat) : Bool :=
  let pats := randomPatterns p.count p.width p.height seed
  Spec.PatternDict.decode p (encodePatternDict p pats) == some pats

-- Every template, MMR, HDPW 1 … 255 (A1 below the signed-byte range above 128).
#guard (List.range 4).all fun t => dictRT ⟨false, 3 + t, 4, 5, t⟩ (3 * t)
#guard dictRT ⟨true, 6, 3, 4, 0⟩ 11 && dictRT ⟨true, 1, 1, 0, 0⟩ 12
#guard dictRT ⟨false, 1, 2, 3, 1⟩ 4 && dictRT ⟨false, 128, 2, 1, 0⟩ 5
#guard dictRT ⟨false, 129, 2, 1, 0⟩ 1 && dictRT ⟨false, 255, 1, 1, 2⟩ 2 &&
  dictRT ⟨true, 255, 2, 1, 0⟩ 3 && dictRT ⟨false, 200, 1, 0, 3⟩ 6

/-- Grey-scale round trip (the image with skipped values zeroed). -/
private def grayRT (p : Spec.GrayScale.Params) (vals : List (List Nat)) : Bool :=
  let v := zeroSkipped p vals
  Spec.GrayScale.decode p (encodeGrayScale p v) == some v

/-- A skip mask: a diagonal band. -/
private def band : Spec.Bitmap := Spec.Bitmap.ofFn 8 7 fun x y => (x + y) % 5 < 2

-- Arithmetic, all templates, 0–5 planes; MMR 1–4 planes; arithmetic with a skip mask (which
-- MMR ignores).
#guard (List.range 4).all fun t =>
  grayRT { mmr := false, bpp := t + 2, width := 9, height := 6, template := t }
    (randomImage 9 6 (2 ^ (t + 2)) (17 + t))
#guard grayRT { mmr := false, bpp := 1, width := 5, height := 3, template := 1 }
    (randomImage 5 3 2 99) &&
  grayRT { mmr := false, bpp := 0, width := 3, height := 2, template := 0 } [[0, 0, 0], [0, 0, 0]]
#guard (List.range 4).all fun k =>
  grayRT { mmr := true, bpp := k + 1, width := 11, height := 5, template := 0 }
    (randomImage 11 5 (2 ^ (k + 1)) (5 + k))
#guard (List.range 4).all fun t =>
  grayRT { mmr := false, skip := some band, bpp := 3, width := 8, height := 7, template := t }
    (randomImage 8 7 8 (41 + t))
#guard grayRT { mmr := true, skip := some band, bpp := 2, width := 8, height := 7, template := 0 }
    (randomImage 8 7 4 43)
-- Skipped values really are dropped: they come back as 0.
#guard
  let p : Spec.GrayScale.Params :=
    { mmr := false, skip := some band, bpp := 3, width := 8, height := 7, template := 0 }
  let img := randomImage 8 7 8 41
  zeroSkipped p img != img

/-- A halftone region over a rotated grid (HRX = 3.5, HRY = 1.25). -/
private def htParams (mmr skip dp : Bool) (op : CombOp) (t : Nat) : Spec.Halftone.Params :=
  { width := 23, height := 19, mmr, template := t, enableSkip := skip, combOp := op,
    defPixel := dp, gridWidth := 7, gridHeight := 6, gridX := -700, gridY := 300,
    vecX := 896, vecY := 320, patWidth := 4, patHeight := 3 }

/-- Halftone round trip: the spec decodes the region the patterns of the (skip-zeroed) grid
render, and successfully. -/
private def htRT (p : Spec.Halftone.Params) (n seed : Nat) : Bool :=
  let pats := randomPatterns n p.patWidth p.patHeight seed
  let img := gridValues p n (randomImage p.gridWidth p.gridHeight n seed)
  let r := Spec.Halftone.decode p pats (encodeHalftone p pats img)
  r.isSome &&
    r == Spec.Halftone.renderRows p pats 0 img (Spec.Bitmap.new p.width p.height p.defPixel)

-- Skip on/off, MMR, every operator, both HDEFPIXEL values, every template, 1, 2, 5, 16 patterns.
#guard [CombOp.or, .and, .xor, .xnor, .replace].all fun op =>
  htRT (htParams false true true op 1) 5 3 && htRT (htParams false false false op 0) 5 4 &&
    htRT (htParams true false true op 0) 5 5 && htRT (htParams true true false op 0) 2 6
#guard (List.range 4).all fun t => htRT (htParams false true false .or t) 16 (t + 9)
#guard htRT (htParams false false true .xor 2) 1 7
-- An axis-aligned grid (HRX = 4.0, HRY = 0) with a negative offset, the Annex H.1 layout.
#guard
  let p : Spec.Halftone.Params :=
    { htParams false true false .or 0 with gridX := -256, gridY := -128, vecX := 1024, vecY := 0 }
  htRT p 16 8

-- `halftoneOf` reproduces a target that is exactly a tiling of the patterns (4 × 4 cells,
-- HRX = 4.0), and drops the cells the skip rule removes.
#guard
  let p : Spec.Halftone.Params :=
    { width := 16, height := 12, mmr := false, template := 0, enableSkip := false,
      combOp := .or, defPixel := false, gridWidth := 4, gridHeight := 3, gridX := 0, gridY := 0,
      vecX := 1024, vecY := 0, patWidth := 4, patHeight := 4 }
  let pats := randomPatterns 6 4 4 21
  let img := randomImage 4 3 6 22
  let tgt := Spec.Halftone.renderRows p pats 0 img (Spec.Bitmap.new 16 12 false)
  tgt.isSome && tgt.map (halftoneOf p pats) == some img &&
    (tgt.map (halftoneOf { p with enableSkip := true, gridWidth := 5 } pats)).map
      (·.map (·.getD 4 7)) == some [0, 0, 0]

/-- Parses the built segment data and decodes it with the spec (the region as rows). -/
private def segRT (pd : PatternDictHeader) (ht : HalftoneHeader) (seed : Nat) : Bool :=
  let pats := randomPatterns (pd.grayMax + 1) pd.width pd.height seed
  let vals := randomImage ht.gridWidth ht.gridHeight (pd.grayMax + 1) seed
  let pdData := patternDictData pd pats
  let htData := halftoneData ht pd pats vals
  match parsePatternDictHeader (Reader.ofByteArray ⟨pdData.toArray⟩),
      parseHalftoneHeader (Reader.ofByteArray ⟨htData.toArray⟩) with
  | .ok (pd', r1), .ok (ht', r2) =>
    let p := Spec.Halftone.Params.ofHeader ht pd
    pd' == pd && ht' == ht &&
      Spec.PatternDict.decode (.ofHeader pd') (pdData.drop r1.pos) == some pats &&
      (Spec.Halftone.decode (.ofHeader ht' pd') pats (htData.drop r2.pos)).isSome &&
      Spec.Halftone.decode (.ofHeader ht' pd') pats (htData.drop r2.pos) ==
        Spec.Halftone.renderRows p pats 0 (gridValues p pats.length vals)
          (Spec.Bitmap.new p.width p.height p.defPixel)
  | _, _ => false

/-- A halftone header for `segRT`. -/
private def htHeader (mmr skip : Bool) (t : Nat) (op : CombOp) : HalftoneHeader :=
  { region := { width := 30, height := 20, x := 5, y := 7, op := .or },
    flags := { mmr, template := t, enableSkip := skip, combOp := op, defPixel := true },
    gridWidth := 9, gridHeight := 7, gridX := -300, gridY := 200, vecX := 900, vecY := 300 }

#guard segRT { mmr := false, template := 0, width := 4, height := 3, grayMax := 7 }
  (htHeader false true 1 .xor) 1
#guard segRT { mmr := true, template := 0, width := 5, height := 2, grayMax := 2 }
  (htHeader true false 0 .and) 2
#guard segRT { mmr := false, template := 2, width := 130, height := 1, grayMax := 1 }
  (htHeader false false 3 .replace) 3

end Checks

end JBIG2.Encode.Halftone
