import JBIG2.PatternDict
import JBIG2.Halftone
import JBIG2.File
import JBIG2Spec.Halftone.Checks
import JBIG2Encode.Generic
import JBIG2Encode.Mmr
import Tests.Generic

/-!
# Tests: fast pattern dictionary, grey-scale image and halftone decoders = spec (task 6.2)

Plan.md §4 (C10), §5.2 "Halftones", §8; T.88 6.6, 6.7, Annex C (secondary sources only, see
`JBIG2Spec/PatternDict.lean`, `JBIG2Spec/GrayScale.lean`, `JBIG2Spec/Halftone.lean`).

1. **Pattern dictionaries, random data** (`N` cases, `JBIG2_HALFTONE_CASES`, default 60):
   random HDMMR, HDTEMPLATE 0–3 (sometimes 4: refused by both), HDPW 1–12 or 129–200
   (A1 = (−HDPW, 0) below −128), HDPH, GRAYMAX; random bytes inside a larger buffer.
   `PatternDict.decode` and `Spec.PatternDict.decode` give the same patterns or both fail.
2. **Pattern dictionaries, encoded** (`JBIG2Spec/Halftone/Checks.lean`'s setup: the
   collective bitmap coded with Table 27's parameters or MMR): the patterns come back, and
   fast = spec; then one mutated byte (fast = spec, whatever happens). HDPW = 130, 200, 255.
3. **Grey-scale images, random data**: random GSMMR, GSBPP 0–4, GSTEMPLATE 0–3 (sometimes
   4), with or without a random skip mask: fast values (`GrayScale.value` on the true planes)
   = `Spec.GrayScale.decode`, or both fail.
4. **Halftone regions, random data and encoded**: random grids (rotated, HRY ≠ 0, negative
   offsets), 1–6 random patterns, HENABLESKIP, HMMR, HTEMPLATE 0–3, HDEFPIXEL, all five
   operators; random bytes (fast = spec) and grey-scale images encoded as in `Checks.lean`
   (the result is the patterns rendered from the image by the spec, and fast = spec); then
   one mutated byte. A dictionary with HDPW > 128 feeds a halftone region end to end.
5. **`decodeRegion`**: the limits (patterns, grid cells, grid side, region size, work),
   HNUMPATS = 0, equality with `decode`.
6. **Annex H.1** pages 1 (MMR) and 2 (arithmetic): the pattern dictionary and halftone region
   segment data inline (as the spec's `#guard`s), decoded by `decodeRegion`, = spec = the
   region as jbig2dec 0.20 decodes it.
7. **Corpus** (skipped when `corpus/files` is absent): `amb_1.jb2`, `amb_2.jb2` — the pattern
   dictionary (segment 2) and the halftone region (segment 3), parsed with `parseFile`,
   decoded by `decodeRegion`; the dictionary compared with the spec, the region too with
   `JBIG2_HALFTONE_SPEC=1` (the list-based spec on an 800 × 1200 region: over 10 minutes
   interpreted, not run by default); the region compared with
   the page jbig2dec writes (`jbig2dec -t pbm`, when installed) inside the region's rectangle.
-/

namespace JBIG2.Tests.Halftone

open JBIG2
open JBIG2.Tests.Generic (below randBytes pbmRaster force)

/-- Runs one named check, printing a line on failure; returns 1 on failure, 0 on success. -/
def expect (name : String) (ok : Bool) : IO Nat := do
  if ok then return 0
  IO.eprintln s!"  FAIL halftone: {name}"
  return 1

/-- A reader over `data`, placed after `pre` inside a larger buffer (trailing byte `0x77`). -/
def readerOf (pre data : List UInt8) : Reader :=
  let buf : ByteArray := ⟨(pre ++ data ++ [0x77]).toArray⟩
  if h : pre.length + data.length ≤ buf.size then
    { data := buf, pos := pre.length, stop := pre.length + data.length, stop_le := h,
      pos_le := by omega }
  else Reader.ofByteArray buf

/-- A fast bitmap with the pixels of a spec bitmap. -/
def ofSpec (b : Spec.Bitmap) : Bitmap :=
  (List.range b.height).foldl (fun bm y =>
    (List.range b.width).foldl (fun bm x => bm.set x y (b.get x y)) bm)
    (Bitmap.alloc b.width b.height false)

/-- A random `w × h` spec bitmap of density `dens / 16`. -/
def randSpecBitmap (w h dens : Nat) (s : UInt64) : Spec.Bitmap × UInt64 :=
  let (b, s) := Tests.Generic.randBitmap w h dens s
  (b.toSpec, s)

/-- `n` random `w × h` spec bitmaps. -/
def randPatterns : Nat → Nat → Nat → UInt64 → List Spec.Bitmap → List Spec.Bitmap × UInt64
  | 0, _, _, s, acc => (acc.reverse, s)
  | n + 1, w, h, s, acc =>
    let (b, s) := randSpecBitmap w h 6 s
    randPatterns n w h s (b :: acc)

/-- Mutates byte `i % len` to `v`. -/
def mutate (data : List UInt8) (i : Nat) (v : UInt8) : List UInt8 :=
  if data.isEmpty then data else data.set (i % data.length) v

/-- Outcome counters: agree (success), both fail, differ. -/
abbrev Counts := Nat × Nat × Nat

/-- Adds an outcome (`0` agree, `1` both fail, `2` differ). -/
def Counts.add (c : Counts) (k : Nat) : Counts :=
  match k with
  | 0 => (c.1 + 1, c.2.1, c.2.2)
  | 1 => (c.1, c.2.1 + 1, c.2.2)
  | _ => (c.1, c.2.1, c.2.2 + 1)

/-- A small limit set for the random cases (bitmaps well within, so that no limit is hit). -/
def L : Limits := Limits.default

/-! ## Pattern dictionaries -/

/-- Fast vs spec on a pattern dictionary: `0` same patterns, `1` both fail, `2` differ. -/
def dictCase (p : Spec.PatternDict.Params) (pre data : List UInt8) : Nat :=
  match PatternDict.decode L p (readerOf pre data), Spec.PatternDict.decode p data with
  | .ok pats, some sp => if pats.toList.map Bitmap.toSpec == sp then 0 else 2
  | .error _, none => 1
  | _, _ => 2

/-- Random dictionary parameters (module doc, item 1). -/
def randDictParams (s : UInt64) : Spec.PatternDict.Params × UInt64 :=
  let (mmr, s) := below s 3
  let (t, s) := below s 9
  let (wide, s) := below s 6
  let (w, s) := below s (if wide == 0 then 72 else 12)
  let w := if wide == 0 then 129 + w else w + 1
  let (h, s) := below s 6
  let (gm, s) := below s (if wide == 0 then 2 else 8)
  (⟨mmr == 0, w, h + 1, gm, if t == 8 then 4 else t % 4⟩, s)

/-- The collective bitmap of spec patterns side by side (`Checks.lean`'s `collectiveOf`). -/
def collectiveOf (p : Spec.PatternDict.Params) (pats : List Spec.Bitmap) : Spec.Bitmap :=
  Spec.Bitmap.ofFn p.collectiveWidth p.height fun x y =>
    (pats.getD (x / p.width) (Spec.Bitmap.new 0 0 false)).get (x % p.width) y

/-- The data of a pattern dictionary (Table 27 parameters, or MMR with or without EOFB). -/
def encodeDict (p : Spec.PatternDict.Params) (pats : List Spec.Bitmap) (eofb : Bool) :
    List UInt8 :=
  if p.mmr then Encode.Mmr.encodeBytes (collectiveOf p pats) eofb
  else Encode.Generic.encodeBytes (Spec.PatternDict.genericParams p) (collectiveOf p pats)

/-- An encoded dictionary: the patterns come back from the fast decoder, = spec. -/
def dictRoundTrip (p : Spec.PatternDict.Params) (s : UInt64) : Bool × UInt64 :=
  let (pats, s) := randPatterns p.count p.width p.height s []
  let data := encodeDict p pats (s % 2 == 0)
  match PatternDict.decode L p (readerOf [1, 2] data) with
  | .ok fp => (fp.toList.map Bitmap.toSpec == pats && dictCase p [] data == 0, s)
  | .error _ => (false, s)

/-- Sections 1 and 2. -/
def dictChecks (n : Nat) : IO Nat := do
  let mut f := 0
  let mut s : UInt64 := 0x6A7D1C
  let mut c : Counts := (0, 0, 0)
  for i in [0:n] do
    let (p, s1) := randDictParams s
    let (len, s2) := below s1 60
    let (data, s3) := randBytes 2 len s2 []
    let (pre, s4) := randBytes 0 (i % 3) s3 []
    s := s4
    let k := dictCase p pre data
    c := c.add k
    if k == 2 then f := f + (← expect s!"dict random {i}: {repr p}" false)
  IO.println s!"  halftone: dictionaries, random data: {c.1} agree, {c.2.1} both fail, \
    {c.2.2} differ"
  -- encoded
  let mut enc := 0
  let mut mc : Counts := (0, 0, 0)
  for i in [0:n / 2 + 8] do
    let (p, s1) := randDictParams s
    let p := { p with template := p.template % 4 }
    let (ok, s2) := dictRoundTrip p s1
    let (mi, s3) := below s2 1000
    let (mv, s4) := below s3 256
    s := s4
    enc := enc + 1
    f := f + (← expect s!"dict encoded {i}: {repr p}" ok)
    let (pats, _) := randPatterns p.count p.width p.height s4 []
    let k := dictCase p [] (mutate (encodeDict p pats true) mi (UInt8.ofNat mv))
    mc := mc.add k
    if k == 2 then f := f + (← expect s!"dict mutated {i}: {repr p}" false)
  for (p, sd) in [((⟨false, 130, 2, 1, 0⟩ : Spec.PatternDict.Params), 1),
      (⟨false, 200, 3, 2, 1⟩, 2), (⟨false, 255, 1, 1, 2⟩, 3), (⟨false, 255, 2, 0, 3⟩, 4),
      (⟨true, 255, 2, 2, 0⟩, 5)] do
    let (ok, _) := dictRoundTrip p sd
    f := f + (← expect s!"dict HDPW {p.width} T{p.template} mmr={p.mmr}" ok)
    enc := enc + 1
  IO.println s!"  halftone: dictionaries, {enc} encoded round trips (HDPW up to 255); mutated: \
    {mc.1} agree, {mc.2.1} both fail, {mc.2.2} differ"
  return f

/-! ## Grey-scale images -/

/-- The values of the fast true planes, as the spec's rows of values. -/
def valuesOf (w h : Nat) (planes : List Bitmap) : List (List Nat) :=
  (List.range h).map fun y => (List.range w).map fun x => GrayScale.value planes x y

/-- Fast vs spec on a grey-scale image. -/
def grayCase (p : GrayScale.Params) (pre data : List UInt8) : Nat :=
  match GrayScale.decode L p (readerOf pre data), Spec.GrayScale.decode p.toSpec data with
  | .ok planes, some vs => if valuesOf p.width p.height planes == vs then 0 else 2
  | .error _, none => 1
  | _, _ => 2

/-- An unterminated white plane must fail in both decoders. Check the exact fast
diagnostic at an absolute offset, including any preceding planes and a byte prefix. -/
private def missingMarker (n : Nat) (data : List UInt8) (want : Error) : Bool :=
  let p : GrayScale.Params := { mmr := true, bpp := n, width := 1, height := 1, template := 0 }
  match GrayScale.decode L p (readerOf [0xAB] data), Spec.GrayScale.decode p.toSpec data with
  | .error e, none => e == want
  | _, _ => false

/-- Each 1×1 white plane consists of one V0 bit, 24 EOFB bits, then seven padding bits. -/
private def markerChecks : IO Nat := do
  let raw : List UInt8 := [0x80]
  let full : List UInt8 := [0x80, 0x08, 0, 0x80]
  let data := full ++ full ++ [0xBC]
  let mut f := 0
  f := f + (← expect "two MMR planes consume eight bytes and leave the tail"
    (match GrayScale.mmrPlanes L 1 1 2 (readerOf [0xAB] data),
        Spec.GrayScale.mmrPlanes 1 1 2 (bitsOfList data) with
    | .ok (bs, r), some (planes, rest) =>
      bs.map Bitmap.toSpec == planes && planes == List.replicate 2 (Spec.Bitmap.new 1 1 false) &&
        r.pos == 9 && rest == bitsOfList [0xBC]
    | _, _ => false))
  f := f + (← expect "two bare MMR planes"
    (missingMarker 2 (raw ++ raw) (Error.truncated .mmr 1)))
  f := f + (← expect "first MMR plane lacks EOFB"
    (missingMarker 2 (raw ++ full) (Error.malformed .mmr 1 (a := 6))))
  f := f + (← expect "alternating EOFB missing from middle MMR plane"
    (missingMarker 3 (full ++ raw ++ full) (Error.malformed .mmr 5 (a := 6))))
  f := f + (← expect "alternating EOFB missing from final MMR plane"
    (missingMarker 2 (full ++ raw) (Error.truncated .mmr 5)))
  f := f + (← expect "single MMR plane lacks EOFB"
    (missingMarker 1 raw (Error.truncated .mmr 1)))
  return f

/-- Section 3. -/
def grayChecks (n : Nat) : IO Nat := do
  let mut f := 0
  let mut s : UInt64 := 0x9A11
  let mut c : Counts := (0, 0, 0)
  for i in [0:n] do
    let (mmr, s1) := below s 3
    let (bpp, s2) := below s1 5
    let (w, s3) := below s2 14
    let (h, s4) := below s3 9
    let (t, s5) := below s4 9
    let (sk, s6) := below s5 2
    let (mask, s7) := Tests.Generic.randBitmap (w + 1) (h + 1) 5 s6
    let (len, s8) := below s7 50
    let (data, s9) := randBytes 2 len s8 []
    s := s9
    let p : GrayScale.Params :=
      { mmr := mmr == 0, skip := (if sk == 0 then some mask else none), bpp,
        width := w + 1, height := h + 1, template := if t == 8 then 4 else t % 4 }
    let k := grayCase p [] data
    c := c.add k
    if k == 2 then f := f + (← expect s!"gray random {i}" false)
  IO.println s!"  halftone: grey-scale images, random data: {c.1} agree, {c.2.1} both fail, \
    {c.2.2} differ"
  return f

/-! ## Halftone regions -/

/-- Fast vs spec on a halftone region. -/
def htCase (p : Spec.Halftone.Params) (pats : List Spec.Bitmap) (pre data : List UInt8) :
    Nat :=
  match Halftone.decode L p (pats.map ofSpec).toArray (readerOf pre data),
      Spec.Halftone.decode p pats data with
  | .ok b, some sb => if b.toSpec == sb then 0 else 2
  | .error _, none => 1
  | _, _ => 2

/-- The combination operator of index `k`. -/
def opOf (k : Nat) : CombOp :=
  match k with
  | 0 => .or | 1 => .and | 2 => .xor | 3 => .xnor | _ => .replace

/-- Random halftone parameters with `HPW × HPH` patterns: a small region, a grid of up to
7 × 6 cells, rotated or not, offsets possibly negative. -/
def randHtParams (pw ph : Nat) (s : UInt64) : Spec.Halftone.Params × UInt64 :=
  let (w, s) := below s 24
  let (h, s) := below s 20
  let (mmr, s) := below s 3
  let (t, s) := below s 4
  let (sk, s) := below s 2
  let (op, s) := below s 5
  let (dp, s) := below s 2
  let (gw, s) := below s 7
  let (gh, s) := below s 6
  let (gx, s) := below s 2048
  let (gy, s) := below s 2048
  let (rx, s) := below s 1200
  let (rot, s) := below s 2
  let (ry, s) := below s 400
  ({ width := w + 1, height := h + 1, mmr := mmr == 0, template := t, enableSkip := sk == 0,
     combOp := opOf op, defPixel := dp == 0, gridWidth := gw + 1, gridHeight := gh + 1,
     gridX := (gx : Int) - 1024, gridY := (gy : Int) - 1024, vecX := rx + 128,
     vecY := if rot == 0 then ry else 0, patWidth := pw, patHeight := ph }, s)

/-- Coded bit plane `j` of a grey-scale image (`Checks.lean`'s `codedPlane`). -/
def codedPlane (w h : Nat) (img : List (List Nat)) (j : Nat) : Spec.Bitmap :=
  Spec.Bitmap.ofFn w h fun x y =>
    let v := (img.getD y []).getD x 0
    (v ^^^ (v >>> 1)) >>> j % 2 == 1

/-- The data of a grey-scale image (`Checks.lean`'s `encodeGray`): one MQ stream over all
planes, or one MMR bitmap per plane (EOFB after each plane). -/
def encodeGray (p : Spec.GrayScale.Params) (img : List (List Nat)) : List UInt8 :=
  let planes := (List.range p.bpp).reverse.map (codedPlane p.width p.height img)
  if p.mmr then
    planes.flatMap fun pl => Encode.Mmr.encodeBytes pl true
  else
    let gp := Spec.GrayScale.genericParams p
    Encode.MQ.encodeFresh (Spec.Generic.contextCount gp)
      (planes.flatMap (Encode.Generic.encode gp))

/-- A random grid image of values below `m` (skipped cells 0 when the mask is used). -/
def randImage (p : Spec.Halftone.Params) (m : Nat) (s : UInt64) : List (List Nat) × UInt64 :=
  let mask := Spec.Halftone.skipMask p
  let useMask := p.enableSkip && !p.mmr
  (List.range p.gridHeight).foldl (fun (acc : List (List Nat) × UInt64) y =>
    let (row, s) := (List.range p.gridWidth).foldl (fun (r : List Nat × UInt64) x =>
      let (v, s) := below r.2 m
      ((if useMask && mask.get x y then 0 else v) :: r.1, s)) ([], acc.2)
    (acc.1 ++ [row.reverse], s)) ([], s)

/-- Encoded halftone: decode with both, compare with the spec's rendering of the image;
returns (ok, data). -/
def htRoundTrip (p : Spec.Halftone.Params) (pats : List Spec.Bitmap) (s : UInt64) :
    Bool × List UInt8 × UInt64 :=
  let (img, s) := randImage p pats.length s
  let data := encodeGray (Spec.Halftone.grayParams p pats.length) img
  let expected := Spec.Halftone.renderRows p pats 0 img
    (Spec.Bitmap.new p.width p.height p.defPixel)
  let ok := match Halftone.decode L p (pats.map ofSpec).toArray (readerOf [3] data) with
    | .ok b => expected.isSome && some b.toSpec == expected && htCase p pats [] data == 0
    | .error _ => false
  (ok, data, s)

/-- Section 4. -/
def htChecks (n : Nat) : IO Nat := do
  let mut f := 0
  let mut s : UInt64 := 0x4A1F70
  let mut c : Counts := (0, 0, 0)
  let mut mc : Counts := (0, 0, 0)
  let mut skips := 0
  for i in [0:n] do
    let (np, s1) := below s 6
    let (pw, s2) := below s1 6
    let (ph, s3) := below s2 5
    let (pats, s4) := randPatterns (np + 1) (pw + 1) (ph + 1) s3 []
    let (p, s5) := randHtParams (pw + 1) (ph + 1) s4
    let (len, s6) := below s5 50
    let (data, s7) := randBytes 2 len s6 []
    -- random data
    let k := htCase p pats [0xAB] data
    c := c.add k
    if k == 2 then f := f + (← expect s!"halftone random {i}: {repr p}" false)
    -- encoded
    let (ok, enc, s8) := htRoundTrip p pats s7
    f := f + (← expect s!"halftone encoded {i}: {repr p}" ok)
    if p.enableSkip && (Spec.Halftone.skipMask p).rows.flatten.any id then skips := skips + 1
    let (mi, s9) := below s8 1000
    let (mv, s10) := below s9 256
    s := s10
    let k := htCase p pats [] (mutate enc mi (UInt8.ofNat mv))
    mc := mc.add k
    if k == 2 then f := f + (← expect s!"halftone mutated {i}: {repr p}" false)
  IO.println s!"  halftone: regions, random data: {c.1} agree, {c.2.1} both fail, {c.2.2} differ; \
    {n} encoded ({skips} with skipped cells); mutated: {mc.1} agree, {mc.2.1} both fail, \
    {mc.2.2} differ"
  -- Every operator and HDEFPIXEL on one fixed rotated grid, arithmetic and MMR.
  let (pats, _) := randPatterns 5 4 3 77 []
  for k in [0:5] do
    for dp in [false, true] do
      for mmr in [false, true] do
        let p : Spec.Halftone.Params :=
          { width := 23, height := 19, mmr, template := k % 4, enableSkip := !dp,
            combOp := opOf k, defPixel := dp, gridWidth := 7, gridHeight := 6, gridX := -700,
            gridY := 300, vecX := 896, vecY := 320, patWidth := 4, patHeight := 3 }
        let (ok, _, _) := htRoundTrip p pats (UInt64.ofNat (k + 10))
        f := f + (← expect s!"halftone op {k} defPixel {dp} mmr {mmr}" ok)
  -- End to end: a dictionary with HDPW = 140 (A1 = (−140, 0)) feeds a halftone region.
  let dp : Spec.PatternDict.Params := ⟨false, 140, 2, 2, 0⟩
  let (dpats, _) := randPatterns 3 140 2 5 []
  match PatternDict.decode L dp (readerOf [] (encodeDict dp dpats false)) with
  | .error _ => f := f + (← expect "HDPW 140 dictionary" false)
  | .ok fp =>
    let pats := fp.toList.map Bitmap.toSpec
    let p : Spec.Halftone.Params :=
      { width := 300, height := 9, mmr := false, template := 0, enableSkip := true,
        combOp := .or, defPixel := false, gridWidth := 3, gridHeight := 4, gridX := -10000,
        gridY := -256, vecX := 140 * 256, vecY := 0, patWidth := 140, patHeight := 2 }
    let (ok, _, _) := htRoundTrip p pats 9
    f := f + (← expect "HDPW 140 dictionary → halftone" (pats == dpats && ok))
  return f

/-! ## `decodeRegion` -/

/-- A halftone header for `p`. -/
def htHeader (p : Spec.Halftone.Params) : HalftoneHeader :=
  { region := { width := p.width, height := p.height, x := 0, y := 0, op := .or },
    flags := { mmr := p.mmr, template := p.template, enableSkip := p.enableSkip,
               combOp := p.combOp, defPixel := p.defPixel },
    gridWidth := p.gridWidth, gridHeight := p.gridHeight, gridX := p.gridX, gridY := p.gridY,
    vecX := p.vecX, vecY := p.vecY }

/-- The limit kind of an error, if it is a limit. -/
def limitOf {α : Type} (r : Except Error α) : Option LimitKind :=
  match r with
  | .error e => e.limit?
  | .ok _ => none

/-- Section 5. -/
def regionChecks : IO Nat := do
  let mut f := 0
  -- pattern dictionaries
  let dp : Spec.PatternDict.Params := ⟨false, 5, 3, 6, 1⟩
  let (dpats, _) := randPatterns 7 5 3 21 []
  let data := encodeDict dp dpats false
  let hd : PatternDictHeader :=
    { mmr := false, template := 1, width := 5, height := 3, grayMax := 6 }
  let r := readerOf [9, 9] data
  let ok := match PatternDict.decodeRegion L hd r, PatternDict.decode L dp r with
    | .ok a, .ok b => a.toList.map Bitmap.toSpec == dpats && b.toList.map Bitmap.toSpec == dpats
    | _, _ => false
  f := f + (← expect "dict decodeRegion = decode" ok)
  f := f + (← expect "dict maxPatterns"
    (limitOf (PatternDict.decodeRegion { L with maxPatterns := 6 } hd r) == some .patterns))
  f := f + (← expect "dict collective side"
    (limitOf (PatternDict.decodeRegion { L with maxPageSide := 34 } hd r) == some .pageSide))
  f := f + (← expect "dict collective area"
    (limitOf (PatternDict.decodeRegion { L with maxPageArea := 104 } hd r) == some .pageArea))
  f := f + (← expect "dict huge GRAYMAX refused before allocation"
    (limitOf (PatternDict.decodeRegion L { hd with grayMax := 0xFFFFFFFF } r) == some .patterns))
  f := f + (← expect "dict HDTEMPLATE 4 malformed"
    (match PatternDict.decodeRegion L { hd with template := 4 } r with
     | .error e => e.kind == .malformed | .ok _ => false))
  -- halftone regions
  let (pats, _) := randPatterns 5 4 3 31 []
  let p : Spec.Halftone.Params :=
    { width := 23, height := 19, mmr := false, template := 2, enableSkip := true,
      combOp := .xor, defPixel := true, gridWidth := 7, gridHeight := 6, gridX := -700,
      gridY := 300, vecX := 896, vecY := 320, patWidth := 4, patHeight := 3 }
  let (_, hdata, _) := htRoundTrip p pats 3
  let hr := readerOf [] hdata
  let fp := (pats.map ofSpec).toArray
  let hh := htHeader p
  let ok := match Halftone.decodeRegion L hh fp hr, Spec.Halftone.decode p pats hdata with
    | .ok b, some sb => b.toSpec == sb
    | _, _ => false
  f := f + (← expect "halftone decodeRegion = spec" ok)
  f := f + (← expect "halftone HNUMPATS = 0"
    (match Halftone.decodeRegion L hh #[] hr with
     | .error e => e.kind == .malformed && e.b == 2 | .ok _ => false))
  f := f + (← expect "halftone maxPatterns"
    (limitOf (Halftone.decodeRegion { L with maxPatterns := 4 } hh fp hr) == some .patterns))
  f := f + (← expect "halftone maxGridCells"
    (limitOf (Halftone.decodeRegion { L with maxGridCells := 41 } hh fp hr) == some .gridCells))
  f := f + (← expect "halftone huge grid refused before allocation"
    (limitOf (Halftone.decodeRegion L
      { hh with gridWidth := 0xFFFFFFFF, gridHeight := 0xFFFFFFFF } fp hr) == some .gridCells))
  f := f + (← expect "halftone grid side"
    (limitOf (Halftone.decodeRegion { L with maxPageSide := 6 } hh fp hr) == some .pageSide))
  f := f + (← expect "halftone region area"
    (limitOf (Halftone.decodeRegion { L with maxPageArea := 23 * 19 - 1 } hh fp hr) ==
      some .pageArea))
  f := f + (← expect "halftone work"
    ((limitOf (Halftone.decodeRegion { L with maxWork := 42 * 16 - 1 } hh fp hr) == some .work) &&
    (match Halftone.decodeRegion { L with maxWork := 42 * 16 } hh fp hr with
     | .ok _ => true | .error _ => false)))
  -- A grey value above GRAYMAX: three patterns (HBPP = 2), the value 3 has no pattern.
  let p3 : Spec.Halftone.Params := { p with enableSkip := false, gridWidth := 2, gridHeight := 1 }
  let bad := encodeGray (Spec.Halftone.grayParams p3 3) [[1, 3]]
  let pats3 := pats.take 3
  f := f + (← expect "grey value > GRAYMAX: both fail"
    ((Spec.Halftone.decode p3 pats3 bad).isNone &&
     (match Halftone.decode L p3 (pats3.map ofSpec).toArray (readerOf [] bad) with
      | .error e => e.kind == .malformed && e.a == 3 && e.b == 3 | .ok _ => false)))
  -- One pattern: no plane, every cell gets pattern 0.
  let p1 : Spec.Halftone.Params := { p with mmr := false, template := 3 }
  f := f + (← expect "one pattern (HBPP = 0)" (htCase p1 (pats.take 1) [] [] == 0))
  IO.println "  halftone: decodeRegion limits and edge cases checked"
  return f

/-! ## Annex H.1 -/

/-- Bytes from a hex string (two digits per byte). -/
def hex (s : String) : List UInt8 :=
  let d (c : Char) : Nat := if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10
  let rec go : List Char → List UInt8
    | a :: b :: rest => UInt8.ofNat (16 * d a + d b) :: go rest
    | _ => []
  go s.toList

/-- The Annex H.1 halftone region (32 × 36) as jbig2dec 0.20 decodes it (the spec's
`annexHRegion`). -/
def annexHRegion : List UInt8 := hex
  ("00000222026666ee00026666000000040000222226666eee0026666700000044000222266666eeee" ++
   "0266667f0000044400222266666eeeee266667ff000044460222266666eeeeef66667fff00044466" ++
   "2222666e6eeeeeff6667ffff00444666222666efeeeeefff667fffff0444666622666effeeeeffff" ++
   "67ffffff444666672666efffeeefffff7fffffff4466667f")

/-- Decodes a pattern dictionary segment's data and a halftone region segment's data with the
fast decoders (`decodeRegion`) and with the spec; returns the two PBM rasters. -/
def decodeSegments (pdData htData : List UInt8) : Option (List UInt8) × Option (List UInt8) :=
  match parsePatternDictHeader (Reader.ofByteArray ⟨pdData.toArray⟩),
      parseHalftoneHeader (Reader.ofByteArray ⟨htData.toArray⟩) with
  | .ok (pd, r1), .ok (ht, r2) =>
    let fast := match PatternDict.decodeRegion L pd r1 with
      | .ok pats => match Halftone.decodeRegion L ht pats r2 with
        | .ok b => some b.pbm.toList
        | .error _ => none
      | .error _ => none
    let spec := (Spec.PatternDict.decode (Spec.PatternDict.Params.ofHeader pd)
        (pdData.drop r1.pos)).bind fun pats =>
      (Spec.Halftone.decode (Spec.Halftone.Params.ofHeader ht pd) pats
        (htData.drop r2.pos)).map Spec.Bitmap.pbm
    (fast, spec)
  | _, _ => (none, none)

/-- Section 6. -/
def annexHChecks : IO Nat := do
  let p2 := decodeSegments
    (hex "0604040000000f90716b6d99a7aa497df2e5481fdc68bc6e40bbffac")
    (hex ("0000002000000024000000100000000f0002000000080000000900000000000000000400000087cb" ++
          "821e66a414eb3c4a15faccd6f3b16f4cedbfa7bfffac"))
  let p1 := decodeSegments
    (hex ("0104040000000f20d184611845f2f97c8f11c39e45f2f97d42850aaa84622feeec446222352a0a83" ++
          "b9dcee7780"))
    (hex ("0000002000000024000000100000000f00010000000800000009000000000000000004000000aaaa" ++
          "aaaa8008008036d5556b5ad40040042ee952d2d2d28aa54a00200223e09524b4928a4a925492d2" ++
          "4a292a4940040040"))
  let mut f := 0
  f := f + (← expect "annex H.1 page 2 (arithmetic): fast = spec = jbig2dec"
    (p2.1 == some annexHRegion && p2.2 == some annexHRegion))
  f := f + (← expect "annex H.1 page 1 (MMR): fast = spec = jbig2dec"
    (p1.1 == some annexHRegion && p1.2 == some annexHRegion))
  IO.println "  halftone: annex H.1 pages 1 and 2 halftone regions = spec = jbig2dec"
  return f

/-! ## Corpus -/

/-- Section 7 for one file: the pattern dictionary and the halftone region. -/
def corpusFile (name : String) (withSpec : Bool) : IO Nat := do
  let path : System.FilePath := s!"corpus/files/artifex-tests/jbig2/{name}"
  if !(← path.pathExists) then
    IO.println s!"  halftone: corpus/files absent, {name} skipped"
    return 0
  let data ← IO.FS.readBinFile path
  let inp : Input := { main := data }
  let .ok pf := parseFile Limits.default data | expect s!"{name}: parse" false
  let segs := pf.segments.toList
  let some pds := segs.find? (·.header.type == SegmentType.patternDict)
    | expect s!"{name}: pattern dictionary" false
  let some hts := segs.find? fun sg =>
      sg.header.type == SegmentType.immediateHalftone ||
      sg.header.type == SegmentType.immediateLosslessHalftone
    | expect s!"{name}: halftone region" false
  let .ok r := inp.dataReader pds | expect s!"{name}: dict reader" false
  let .ok (pd, r) := parsePatternDictHeader r | expect s!"{name}: dict header" false
  let .ok hr := inp.dataReader hts | expect s!"{name}: region reader" false
  let .ok (ht, hr) := parseHalftoneHeader hr | expect s!"{name}: region header" false
  let t0 ← IO.monoMsNow
  let res ← force fun _ => match PatternDict.decodeRegion Limits.default pd r with
    | .ok pats => (Halftone.decodeRegion Limits.default ht pats hr).map fun b => (pats, b)
    | .error e => .error e
  let t1 ← IO.monoMsNow
  let .ok (pats, b) := res | expect s!"{name}: decodeRegion" false
  IO.println s!"  halftone: {name}: {pats.size} patterns {pd.width}x{pd.height} \
    (HDMMR={pd.mmr}, T{pd.template}), region {b.width}x{b.height} grid \
    {ht.gridWidth}x{ht.gridHeight} (HMMR={ht.flags.mmr}, T{ht.flags.template}, \
    skip={ht.flags.enableSkip}, op={repr ht.flags.combOp}, def={ht.flags.defPixel}) \
    in {t1 - t0} ms"
  let mut f := 0
  let pdBytes := (r.data.extract r.pos r.stop).data.toList
  let spats := Spec.PatternDict.decode (Spec.PatternDict.Params.ofHeader pd) pdBytes
  f := f + (← expect s!"{name}: dictionary fast = spec"
    (spats == some (pats.toList.map Bitmap.toSpec)))
  if withSpec then
    let htBytes := (hr.data.extract hr.pos hr.stop).data.toList
    let sp := spats.bind fun sp =>
      Spec.Halftone.decode (Spec.Halftone.Params.ofHeader ht pd) sp htBytes
    f := f + (← expect s!"{name}: region fast = spec" (sp == some b.toSpec))
    IO.println s!"  halftone: {name}: region compared with the spec"
  -- jbig2dec's page, inside the region's rectangle
  let (h, tmp) ← IO.FS.createTempFile
  h.flush
  let out ← (some <$> IO.Process.output
      { cmd := "jbig2dec", args := #["-t", "pbm", "-o", tmp.toString, path.toString] })
    <|> pure none
  match out with
  | some o =>
    if o.exitCode == 0 then
      let ref ← IO.FS.readBinFile tmp
      let raster := pbmRaster ref
      -- page width from the header "P4\n<w> <h>\n"
      let hdrStr := String.fromUTF8? (ref.extract 0 (ref.size - raster.size)) |>.getD ""
      let pw := ((hdrStr.splitOn "\n").getD 1 "" |>.splitOn " ").headD "" |>.toNat? |>.getD 0
      let stride := (pw + 7) / 8
      let x0 := ht.region.x
      let y0 := ht.region.y
      let pageGet (x y : Nat) : Bool :=
        let i := y * stride + x / 8
        if h : i < raster.size then (raster[i] >>> (7 - (x % 8)).toUInt8) &&& 1 == 1 else false
      let same := (List.range b.height).all fun y => (List.range b.width).all fun x =>
        pageGet (x0 + x) (y0 + y) == b.get x y
      f := f + (← expect s!"{name}: region = jbig2dec page at ({x0}, {y0})" same)
      IO.println s!"  halftone: {name}: compared with jbig2dec (page width {pw})"
    else IO.println s!"  halftone: jbig2dec failed on {name}, comparison skipped"
  | none => IO.println "  halftone: jbig2dec not installed, comparison skipped"
  try IO.FS.removeFile tmp catch _ => pure ()
  return f

/-! ## Runner -/

/-- The suite (module doc). -/
def run : IO Nat := do
  let n := ((← IO.getEnv "JBIG2_HALFTONE_CASES").bind String.toNat?).getD 60
  let withSpec := (← IO.getEnv "JBIG2_HALFTONE_SPEC") == some "1"
  let mut f := 0
  f := f + (← dictChecks n)
  f := f + (← markerChecks)
  f := f + (← grayChecks n)
  f := f + (← htChecks n)
  f := f + (← regionChecks)
  f := f + (← annexHChecks)
  f := f + (← corpusFile "amb_1.jb2" withSpec)
  f := f + (← corpusFile "amb_2.jb2" withSpec)
  return f

end JBIG2.Tests.Halftone
