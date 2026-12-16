import JBIG2Spec.Halftone
import JBIG2Encode.Generic
import JBIG2Encode.Mmr

/-!
# Checks: pattern dictionaries, grey-scale images and halftone regions built with the reference encoders

Plan.md §4 (C10), §5.2 "Halftones". End-to-end `#guard`s for `JBIG2.Spec.PatternDict.decode`
(T.88 6.7.5), `JBIG2.Spec.GrayScale.decode` (Annex C, C.5) and `JBIG2.Spec.Halftone.decode`
(6.6.5) on data written by the reference encoders `JBIG2.Encode.Generic` (6.2.5.7) and
`JBIG2.Encode.Mmr` (6.2.6). Kept out of the spec modules so that they do not import the
encoders (as `JBIG2Spec/Text/Checks.lean`). Secondary-source caveat: see the module docs of
`JBIG2Spec/PatternDict.lean`, `JBIG2Spec/GrayScale.lean` and `JBIG2Spec/Halftone.lean`.

* A grey-scale image of values `< 2^GSBPP` is Gray-coded (`v XOR (v >> 1)`), cut into planes
  (most significant first) and each plane coded as a generic region: arithmetic — the
  `(context, decision)` pairs of all planes in sequence, coded on one MQ stream from one fresh
  context list (as the decoder reads them); MMR — each plane's bytes (with EOFB)
  one after the other. With a skip mask, skipped values are 0, so every coded plane is 0 there.
* A pattern dictionary's collective bitmap (patterns side by side) is coded with Table 27's
  parameters, including HDPW > 128 (A1 = (−HDPW, 0) below −128).
* A halftone region: the grey-scale image of the grid with HENABLESKIP = 1 and a rotated grid
  (HRY ≠ 0), decoded and compared with the patterns rendered from the known image.
-/

namespace JBIG2.Spec.Halftone.Checks

open JBIG2.Spec (Bitmap)

/-- A linear congruential generator step. -/
private def lcg (x : Nat) : Nat := (x * 1103515245 + 12345) % 0x80000000

/-- `n` pseudo-random numbers below `m` from `seed`. -/
private def randoms (n m seed : Nat) : List Nat :=
  ((List.range n).foldl (fun (acc : List Nat × Nat) _ =>
    let x := lcg acc.2
    (x / 65536 % m :: acc.1, x)) ([], seed)).1.reverse

/-- A `w × h` image of values below `m` (rows of values). -/
private def randomImage (w h m seed : Nat) : List (List Nat) :=
  let vs := randoms (w * h) m seed
  (List.range h).map fun y => (List.range w).map fun x => vs.getD (y * w + x) 0

/-- Coded bit plane `j` of a grey-scale image: bit `j` of the Gray code `v XOR (v >> 1)`. -/
private def codedPlane (w h : Nat) (img : List (List Nat)) (j : Nat) : Bitmap :=
  Bitmap.ofFn w h fun x y =>
    let v := (img.getD y []).getD x 0
    (v ^^^ (v >>> 1)) >>> j % 2 == 1

/-- The coded planes, most significant first. -/
private def codedPlanes (p : GrayScale.Params) (img : List (List Nat)) : List Bitmap :=
  (List.range p.bpp).reverse.map (codedPlane p.width p.height img)

/-- The data of a grey-scale image: arithmetic (one MQ stream, one context list) or MMR (one
byte-aligned MMR bitmap per plane; EOFB after each plane). -/
private def encodeGray (p : GrayScale.Params) (img : List (List Nat)) : List UInt8 :=
  let planes := codedPlanes p img
  if p.mmr then
    planes.flatMap fun pl => Encode.Mmr.encodeBytes pl true
  else
    let gp := GrayScale.genericParams p
    Encode.MQ.encodeFresh (Generic.contextCount gp) (planes.flatMap (Encode.Generic.encode gp))

/-- Encode, then decode with the spec: the same image. -/
private def grayRoundTrip (p : GrayScale.Params) (img : List (List Nat)) : Bool :=
  GrayScale.decode p (encodeGray p img) == some img

-- Arithmetic, all four templates, 1–5 planes.
#guard (List.range 4).all fun t =>
  grayRoundTrip { mmr := false, bpp := t + 2, width := 9, height := 6, template := t }
    (randomImage 9 6 (2 ^ (t + 2)) (17 + t))
#guard grayRoundTrip { mmr := false, bpp := 1, width := 5, height := 3, template := 1 }
  (randomImage 5 3 2 99)

-- MMR, 1–4 planes (EOFB after every plane).
#guard (List.range 4).all fun k =>
  grayRoundTrip { mmr := true, bpp := k + 1, width := 11, height := 5, template := 0 }
    (randomImage 11 5 (2 ^ (k + 1)) (5 + k))

-- The former alternating encoding omits EOFB after the second plane. That plane
-- is the last for bpp = 2 and an interior plane for bpp = 3 and 4.
#guard [2, 3, 4].all fun n =>
  let p : GrayScale.Params := { mmr := true, bpp := n, width := 11, height := 5, template := 0 }
  let planes := codedPlanes p (randomImage 11 5 (2 ^ n) (4 + n))
  let mixed := planes.zipIdx.flatMap fun (pl, i) => Encode.Mmr.encodeBytes pl (i % 2 == 0)
  (GrayScale.decode p mixed).isNone

/-- A skip mask: a diagonal band. -/
private def band : Bitmap := Bitmap.ofFn 8 7 fun x y => (x + y) % 5 < 2

-- Arithmetic with a skip mask: skipped values are 0 and cost no decision.
#guard
  let img := (randomImage 8 7 8 41).zipIdx.map fun (row, y) =>
    row.zipIdx.map fun (v, x) => if band.get x y then 0 else v
  grayRoundTrip
    { mmr := false, skip := some band, bpp := 3, width := 8, height := 7, template := 0 } img

-- The skip mask changes the decoding: without it the same data gives another image.
#guard
  let img := (randomImage 8 7 8 41).zipIdx.map fun (row, y) =>
    row.zipIdx.map fun (v, x) => if band.get x y then 0 else v
  let p : GrayScale.Params :=
    { mmr := false, skip := some band, bpp := 3, width := 8, height := 7, template := 0 }
  let r := GrayScale.decode { p with skip := none } (encodeGray p img)
  r.isSome && r != some img

/-! ## Pattern dictionaries -/

/-- `n` random `w × h` patterns. -/
private def randomPatterns (n w h seed : Nat) : List Bitmap :=
  (List.range n).map fun g =>
    let vs := randoms (w * h) 3 (seed + 7 * g)
    Bitmap.ofFn w h fun x y => vs.getD (y * w + x) 0 == 0

/-- The collective bitmap of patterns side by side. -/
private def collectiveOf (p : PatternDict.Params) (pats : List Bitmap) : Bitmap :=
  Bitmap.ofFn p.collectiveWidth p.height fun x y =>
    (pats.getD (x / p.width) (Bitmap.new 0 0 false)).get (x % p.width) y

/-- The data of a pattern dictionary (Table 27 parameters, or MMR with EOFB). -/
private def encodeDict (p : PatternDict.Params) (pats : List Bitmap) : List UInt8 :=
  if p.mmr then Encode.Mmr.encodeBytes (collectiveOf p pats) true
  else Encode.Generic.encodeBytes (PatternDict.genericParams p) (collectiveOf p pats)

private def dictRoundTrip (p : PatternDict.Params) (seed : Nat) : Bool :=
  let pats := randomPatterns p.count p.width p.height seed
  PatternDict.decode p (encodeDict p pats) == some pats

#guard (List.range 4).all fun t => dictRoundTrip ⟨false, 3 + t, 4, 5, t⟩ (3 * t)
#guard dictRoundTrip ⟨true, 6, 3, 4, 0⟩ 11
-- HDPW = 130 and 255: A1 = (−130, 0) and (−255, 0), below the signed-byte range.
#guard dictRoundTrip ⟨false, 130, 2, 1, 0⟩ 1
#guard dictRoundTrip ⟨false, 255, 1, 1, 2⟩ 2

/-! ## Halftone regions -/

/-- A halftone region over a rotated grid (HRX = 3.5, HRY = 1.25), skip enabled, XOR. -/
private def htParams (mmr skip : Bool) : Params :=
  { width := 23, height := 19, mmr, template := 1, enableSkip := skip, combOp := .xor,
    defPixel := true, gridWidth := 7, gridHeight := 6, gridX := -700, gridY := 300,
    vecX := 896, vecY := 320, patWidth := 4, patHeight := 3 }

/-- Encode a grid image (skipped cells forced to 0), decode the region with the spec, and
compare with the patterns rendered from the image (and require a successful decode). -/
private def halftoneRoundTrip (mmr skip : Bool) (seed : Nat) : Bool :=
  let p := htParams mmr skip
  let pats := randomPatterns 5 4 3 seed
  let gp := grayParams p pats.length
  let mask := skipMask p
  let img := (randomImage 7 6 5 seed).zipIdx.map fun (row, y) =>
    row.zipIdx.map fun (v, x) => if skip && !mmr && mask.get x y then 0 else v
  let r := decode p pats (encodeGray gp img)
  r.isSome && r == renderRows p pats 0 img (Bitmap.new p.width p.height p.defPixel)

#guard halftoneRoundTrip false true 3 && halftoneRoundTrip false false 4 &&
  halftoneRoundTrip true false 5
-- The rotated grid skips some cells and keeps others.
#guard (skipMask (htParams false true)).rows.flatten.any id &&
  (skipMask (htParams false true)).rows.flatten.any (!·)

end JBIG2.Spec.Halftone.Checks
