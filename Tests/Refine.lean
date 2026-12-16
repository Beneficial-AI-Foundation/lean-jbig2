import JBIG2.Refine
import JBIG2.Generic
import JBIG2.Combine
import JBIG2.File
import JBIG2Spec.Refine
import JBIG2Spec.MQ
import JBIG2Encode.MQ
import Tests.Generic

/-!
# Tests: fast generic refinement region decoder = spec (task 4.2)

Plan.md §4 (C8), §5.2, §8; T.88 6.3 (secondary sources only, see `JBIG2Spec/Refine.lean`).

1. **Random data** (`N` cases, `JBIG2_REFINE_CASES`, default 200): a splitmix64 generator
   draws GRTEMPLATE 0 or 1, nominal or random AT pixels (A1 admissible — rows up to 8 above,
   columns ±12, sometimes far left — and A2 anywhere in −20…20; one case in 16 makes A1
   inadmissible or gives template 1 an AT pixel, one in 32 has GRTEMPLATE 2: both decoders
   must refuse), TPGRON on/off, a region of 1–40 × 1–30 pixels (any residue mod 8), a
   **random reference** (its own size 0–44 × 0–34; random density, or blocky with uniform
   areas so that typical prediction finds implicit pixels, or all 0 / all 1), GRREFERENCEDX
   and GRREFERENCEDY in −3…3 or far (up to ±2000, sometimes ±10⁶), random MQ data bytes
   (uniform or `0xFF`-heavy, inside a larger buffer) and **random initial contexts** (the
   template's `2 ^ bits`, or 300 so that indices past the end are read). `JBIG2.Refine.decode`
   and `Spec.Refine.decode` must give the same bitmap (via `Bitmap.toSpec`), the same MQ
   registers and byte pointer, and the same contexts.
2. **Encoded bitmaps**: a region made from the reference (shifted by DX/DY, a few noisy rows)
   is encoded with the spec's contexts and typical prediction (`Encode.MQ.encodeFresh`) and
   must decode back to itself through the fast decoder (and agree with the spec as in 1.);
   the number of cases with implicit (typical-prediction) pixels is printed.
3. **Edge cases**: zero width/height, empty reference, invalid parameters (both `none`);
   `decodeRegion` (size limit, inadmissible A1 → `malformed`, equal to `decode`).
4. **Corpus** (skipped when `corpus/files` is absent): hayro-jbig2's `refine_template0`,
   `_template1`, `_template0_tpgron`, `_template1_tpgron`, `_template0_custom_at`,
   `_template0_custom_at_tpgron`, `refine_lossless`, `refine_refined_region` (an intermediate
   generic region, then a refinement of it, DX = DY = 0 as jbig2dec's 7.4.7.5), `refine_page`
   and `refine_page_part` (no referred segment: the reference is the page area under the
   region, cropped, DX = DY = 0 — see `decodeStream`): the regions are composed on a 163 × 109 page as their headers say, and
   the page must be hayro's reference image `truchet`, which is also what hayro's
   `generic_template0.jbig2` decodes to: its raster's FNV-1a-64 is `0x4a9aab9cabdfdf0b`
   (from `jbig2dec 0.20 -t pbm generic_template0.jbig2`, 2026-12-16), and when `jbig2dec` is
   installed the raster is compared with its output byte for byte.
-/

namespace JBIG2.Tests.Refine

open JBIG2
open JBIG2.MQ (Dec)
open JBIG2.Tests.Generic (splitmix below randBytes randCx randBitmap randAT stateOf regsAgree
  allCxAgree fnv1a force pbmRaster)

/-- Runs one named check, printing a line on failure; returns 1 on failure, 0 on success. -/
def expect (name : String) (ok : Bool) : IO Nat := do
  if ok then return 0
  IO.eprintln s!"  FAIL refine: {name}"
  return 1

/-! ## Random references -/

/-- A `w × h` bitmap of uniform blocks of `bw × bh` pixels, each black or white from `seed`. -/
def blocky (w h bw bh : Nat) (seed : UInt64) : Bitmap :=
  let rec go : Nat → Nat → Bitmap → Bitmap
    | 0, _, b => b
    | n + 1, i, b =>
      let x := i % max w 1
      let y := i / max w 1
      let key := seed + (x / max bw 1).toUInt64 * 1000003 + (y / max bh 1).toUInt64 * 7919
      go n (i + 1) (b.set x y ((splitmix key).1 &&& 1 == 1))
  go (w * h) 0 (Bitmap.alloc w h false)

/-- A random reference: random density, blocky, or uniform. -/
def randRef (s : UInt64) : Bitmap × UInt64 :=
  let (w, s) := below s 45
  let (h, s) := below s 35
  let (kind, s) := below s 8
  match kind with
  | 0 => (Bitmap.alloc w h true, s)
  | 1 => (Bitmap.alloc w h false, s)
  | 2 | 3 | 4 =>
    let (bw, s) := below s 7
    let (bh, s) := below s 6
    let (seed, s) := splitmix s
    (blocky w h (bw + 2) (bh + 2) seed, s)
  | _ =>
    let (dens, s) := below s 17
    randBitmap w h dens s

/-- A reference offset: −3…3, or far (8…2000 either way), or ±10⁶. -/
def randOffset (s : UInt64) : Int × UInt64 :=
  let (k, s) := below s 8
  let (v, s) := below s 2000
  let (sg, s) := below s 2
  let far : Int := if k == 7 && v % 4 == 0 then 1000000 else (v : Int) + 8
  if k < 6 then (((v % 7 : Nat) : Int) - 3, s)
  else (if sg == 0 then far else -far, s)

/-! ## Comparing the fast decoder with the spec -/

/-- One comparison case. -/
structure Case where
  /-- The fast parameters (the spec gets `p.toSpec`). -/
  p : Refine.Params
  /-- The MQ segment. -/
  data : List UInt8
  /-- Bytes placed before the segment in the buffer. -/
  pre : List UInt8
  /-- Initial packed contexts (their number is the context count). -/
  cx : List UInt8
  /-- Expected bitmap, if known (encoded cases). -/
  expected : Option Bitmap := none

/-- Description of a case for failure reports. -/
def Case.desc (c : Case) : String :=
  s!"GRT{c.p.grTemplate} {c.p.width}x{c.p.height} ref {c.p.reference.width}x" ++
  s!"{c.p.reference.height} dx={c.p.refDX} dy={c.p.refDY} tpgron={c.p.tpgron} " ++
  s!"at={repr c.p.atPixels} cx={c.cx.length} data={c.data.length}"

/-- Whether the case takes the fast path. -/
def Case.fast (c : Case) : Bool :=
  match Refine.validate c.p with
  | some (_, offs) => (Refine.shapeOf offs).isSome
  | none => false

/-- Outcome of a case: `0` agree with a bitmap, `1` agree on `none`, `2` disagree. -/
def runCase (c : Case) : Nat :=
  let buf : ByteArray := ⟨(c.pre ++ c.data ++ [0x5A, 0xFF]).toArray⟩
  let start := c.pre.length
  let d0 := Dec.init buf start (start + c.data.length) ⟨c.cx.toArray⟩
  let s0 := Spec.MQ.initdec c.data
  match Refine.decode c.p d0, Spec.Refine.decode c.p.toSpec s0 (c.cx.map stateOf) with
  | none, none => 1
  | some (b, d), some (sb, s, scx) =>
    let exp := match c.expected with
      | none => true
      | some e => b.toSpec == e.toSpec
    if b.toSpec == sb && regsAgree start d s && allCxAgree d.cx scx && exp then 0 else 2
  | _, _ => 2

/-- Random AT pixels for GRTEMPLATE 0 (nominal half of the time; A2 anywhere in −20…20). -/
def randATs0 (s : UInt64) : List ATPixel × UInt64 :=
  let (nom, s) := below s 2
  if nom == 0 then (Spec.Refine.Template.nominalAT .t0, s)
  else
    let (a1, s) := randAT s
    let (x2, s) := below s 41
    let (y2, s) := below s 41
    ([a1, ⟨(x2 : Int) - 20, (y2 : Int) - 20⟩], s)

/-- A random case (`i` varies the prefix length and the inadmissible A1). -/
def genCase (i : Nat) (s : UInt64) : Case × UInt64 :=
  let (k, s) := below s 2
  let (ats, s) := if k == 0 then randATs0 s else ([], s)
  let (bad, s) := below s 16
  let ats := if bad == 0 then
      (if k == 0 then ats.set 0 ⟨(i % 3 : Nat), 0⟩ else [⟨-1, -1⟩]) else ats
  let (t2, s) := below s 32
  let gr := if t2 == 0 then 2 else k
  let (w, s) := below s 40
  let (h, s) := below s 30
  let (ref, s) := randRef s
  let (dx, s) := randOffset s
  let (dy, s) := randOffset s
  let (tp, s) := below s 2
  let (len, s) := below s 80
  let (ff, s) := below s 3
  let (data, s) := randBytes (if ff == 0 then 6 else 0) len s []
  let (pre, s) := randBytes 0 (i % 4) s []
  let (alt, s) := below s 4
  let n := if alt == 0 then 300 else if k == 0 then 8192 else 1024
  let (cx, s) := randCx n s []
  ({ p := { width := w + 1, height := h + 1, grTemplate := gr, reference := ref, refDX := dx,
            refDY := dy, tpgron := tp == 0, atPixels := ats },
     data, pre, cx }, s)

/-- Decision pairs that make the spec decode `b` (spec contexts; with TPGRON a row is coded
typical exactly when every implicit pixel already has its implicit value, SLTP = previous
LTP xor this row's, implicit pixels emit nothing). Also returns whether a pixel was
implicit. -/
def pairsFor (t : Spec.Refine.Template) (offs : Spec.Refine.Offsets) (p : Spec.Refine.Params)
    (b : Spec.Bitmap) : List (Nat × Bool) × Bool :=
  let r := p.reference
  let rowTypical (y : Nat) : Bool :=
    p.tpgron && (List.range b.width).all fun x =>
      match Spec.Refine.implicitAt r p.refDX p.refDY true x y with
      | some v => v == b.get x y
      | none => true
  let rec go : List Nat → Bool → List (Nat × Bool) × Bool
    | [], _ => ([], false)
    | y :: ys, ltp =>
      let l := rowTypical y
      let sltp := if p.tpgron then [(t.sltpContext, Bool.xor ltp l)] else []
      let imp := (List.range b.width).any fun x =>
        (Spec.Refine.implicitAt r p.refDX p.refDY l x y).isSome
      let px := (List.range b.width).flatMap fun x =>
        match Spec.Refine.implicitAt r p.refDX p.refDY l x y with
        | some _ => []
        | none => [(Spec.Refine.contextOf b r p.refDX p.refDY x y offs, b.get x y)]
      let (rest, imps) := go ys l
      (sltp ++ px ++ rest, imp || imps)
  go (List.range b.height) false

/-- A region from the reference: pixel `(x, y)` is the reference's `(x − dx, y − dy)`, with
random pixels flipped in a few noisy rows. -/
def regionFrom (ref : Bitmap) (w h : Nat) (dx dy : Int) (s : UInt64) : Bitmap × UInt64 :=
  let rec go : Nat → Nat → Bitmap → UInt64 → Bitmap × UInt64
    | 0, _, b, s => (b, s)
    | n + 1, i, b, s =>
      let x := i % max w 1
      let y := i / max w 1
      let noisy := (splitmix (y.toUInt64 + 77)).1 % 4 == 0
      let (r, s) := below s 8
      let v := Bool.xor (ref.getI ((x : Int) - dx) ((y : Int) - dy)) (noisy && r == 0)
      go n (i + 1) (b.set x y v) s
  go (w * h) 0 (Bitmap.alloc w h false) s

/-- An encoded case: a region refined from a random reference, encoded with the spec's
contexts, fresh contexts; also whether it has implicit pixels. -/
def genEncoded (i : Nat) (s : UInt64) : (Case × Bool) × UInt64 :=
  let k := i % 2
  let (ats, s) := if k == 0 then randATs0 s else ([], s)
  let (w, s) := below s 36
  let (h, s) := below s 24
  let w := w + 1
  let h := h + 1
  let (ref, s) := randRef s
  let (dxs, s) := below s 7
  let (dys, s) := below s 7
  let dx : Int := (dxs : Int) - 3
  let dy : Int := (dys : Int) - 3
  let (tp, s) := below s 3
  let (b, s) := regionFrom ref w h dx dy s
  let p : Refine.Params :=
    { width := w, height := h, grTemplate := k, reference := ref,
      refDX := dx, refDY := dy, tpgron := (tp != 0), atPixels := ats }
  let n := if k == 0 then 8192 else 1024
  let (data, imp) := match Refine.validate p with
    | some (t, offs) =>
      let (pairs, imp) := pairsFor t offs p.toSpec b.toSpec
      (JBIG2.Encode.MQ.encodeFresh n pairs, imp)
    | none => ([], false)
  (({ p, data, pre := [], cx := List.replicate n 0, expected := some b }, imp), s)

/-! ## Edge cases and `decodeRegion` -/

/-- Edge cases: empty regions and references, invalid parameters. -/
def edgeCases : List (Case × Nat) :=
  let mk (w h gr : Nat) (ats : List ATPixel) (ref : Bitmap) (tp : Bool) : Case :=
    { p := { width := w, height := h, grTemplate := gr, reference := ref, tpgron := tp,
             atPixels := ats },
      data := [0x12, 0x34, 0x56], pre := [], cx := List.replicate 1024 0 }
  let nom := Spec.Refine.Template.nominalAT .t0
  let r := blocky 13 9 3 2 5
  [ (mk 0 0 0 nom r false, 0), (mk 0 5 1 [] r true, 0), (mk 5 0 0 nom r true, 0),
    (mk 1 1 1 [] r true, 0), (mk 9 4 0 nom (Bitmap.alloc 0 0 false) true, 0),
    (mk 9 4 1 [] (Bitmap.alloc 0 7 false) true, 0), (mk 1 9 0 [⟨-3, 0⟩, ⟨9, 9⟩] r true, 0),
    (mk 4 4 2 [] r false, 1), (mk 4 4 0 [⟨0, 0⟩, ⟨-1, -1⟩] r false, 1),
    (mk 4 4 0 [⟨2, 0⟩, ⟨-1, -1⟩] r true, 1), (mk 4 4 0 [⟨-1, -1⟩] r false, 1),
    (mk 4 4 1 [⟨-1, -1⟩, ⟨-1, -1⟩] r false, 1), (mk 4 4 0 [] r false, 1) ]

/-- A refinement region data header for `decodeRegion`. -/
def hdrOf (w h gr : Nat) (tp : Bool) (ats : List ATPixel) : RefineRegionHeader :=
  { region := { width := w, height := h, x := 0, y := 0, op := .or },
    flags := { template := gr, tpgron := tp }, atPixels := ats }

/-- Whether an error is a `limitExceeded`. -/
def isLimit (e : Error) : Bool :=
  match e.kind with
  | .limitExceeded _ => true
  | _ => false

/-- `decodeRegion`: the size limit, an inadmissible A1, and equality with `decode`. -/
def regionChecks : IO Nat := do
  let data : ByteArray := ⟨#[0x00, 0x11, 0x84, 0x3C, 0xD2, 0x7F, 0xFF, 0x13, 0x99]⟩
  let rd : Reader :=
    { data, pos := 2, stop := data.size, stop_le := Nat.le_refl _, pos_le := by decide }
  let ref := blocky 30 20 4 3 9
  let L : Limits := { maxPageSide := 64, maxPageArea := 1000 }
  let nom := Spec.Refine.Template.nominalAT .t0
  let mut f := 0
  f := f + (← expect "decodeRegion: side over the limit"
    (match Refine.decodeRegion L (hdrOf 65 2 0 false nom) ref 0 0 rd with
     | .error e => isLimit e && e.stage == .refine
     | .ok _ => false))
  f := f + (← expect "decodeRegion: area over the limit"
    (match Refine.decodeRegion L (hdrOf 40 30 1 false []) ref 0 0 rd with
     | .error e => isLimit e
     | .ok _ => false))
  f := f + (← expect "decodeRegion: inadmissible A1 is malformed"
    (match Refine.decodeRegion L (hdrOf 10 10 0 false [⟨0, 0⟩, ⟨0, 0⟩]) ref 0 0 rd with
     | .error e => e.kind == .malformed && e.stage == .refine && e.offset == 2
     | .ok _ => false))
  for (gr, tp, ats) in [(0, true, nom), (1, true, []), (0, false, [⟨-2, -1⟩, ⟨3, 1⟩])] do
    let hdr := hdrOf 27 13 gr tp ats
    let p := Refine.Params.ofHeader hdr ref 2 (-1)
    let viaDecode := Refine.decode p (Dec.ofReader rd (MQ.freshContexts (Refine.contextCount p)))
    f := f + (← expect s!"decodeRegion = decode (GRT{gr})"
      (match Refine.decodeRegion L hdr ref 2 (-1) rd, viaDecode with
       | .ok (b, d), some (b', d') =>
         b.toSpec == b'.toSpec && d.pos == d'.pos && d.c == d'.c && d.a == d'.a &&
           d.cx.data.toList == d'.cx.data.toList && d.cx.size == (if gr == 0 then 8192 else 1024)
       | _, _ => false))
  return f

/-! ## Corpus: hayro refinement streams -/

/-- Expected FNV-1a-64 of the `truchet` raster (jbig2dec 0.20 `-t pbm` of hayro's
`generic_template0.jbig2`, header removed, 163 × 109). -/
def expectedTruchet : UInt64 := 0x4a9aab9cabdfdf0b

/-- The hayro streams checked, all of which decode to `truchet`. -/
def corpusStreams : List String :=
  ["refine_template0", "refine_template1", "refine_template0_tpgron", "refine_template1_tpgron",
   "refine_template0_custom_at", "refine_template0_custom_at_tpgron", "refine_lossless",
   "refine_refined_region", "refine_page", "refine_page_part"]

/-- Decodes the generic and refinement regions of a simple stream and composes them on a
`163 × 109` page (page default pixel 0): intermediate regions are stored by segment number,
an immediate region is composed with its operator; a refinement with a referred segment
refines that region (DX = DY = 0), without one it refines **the page area of the region,
cropped** (`GRW × GRH` at (x, y), pixels outside it read 0; DX = DY = 0). The uncropped
page with DX = −x, DY = −y does *not* reproduce `refine_page_part` (checked 2026-12-16), nor
does jbig2dec 0.20 (whole page, DX = 0: its "TODO: subset the image"). -/
def decodeStream (data : ByteArray) : Except String Bitmap := do
  let inp : Input := { main := data }
  let pf ← match parseFile Limits.default data with
    | .ok pf => pure pf
    | .error _ => throw "parse"
  let mut page := Bitmap.alloc 163 109 false
  let mut store : List (Nat × Bitmap) := []
  for sg in pf.segments do
    let ty := sg.header.type
    let isGen := ty == .intermediateGeneric || ty == .immediateGeneric ||
      ty == .immediateLosslessGeneric
    let isRef := ty == .intermediateRefine || ty == .immediateRefine ||
      ty == .immediateLosslessRefine
    if !(isGen || isRef) then continue
    let r ← match inp.dataReader sg with
      | .ok r => pure r
      | .error _ => throw "data reader"
    let (b, ri) ← if isGen then
        match parseGenericRegionHeader r with
        | .ok (hdr, r) => match Generic.decodeRegion Limits.default hdr r with
          | .ok (b, _) => pure (b, hdr.region)
          | .error _ => throw s!"generic region {sg.header.number}"
        | .error _ => throw "generic header"
      else
        match parseRefineRegionHeader r with
        | .ok (hdr, r) =>
          let (ref, dx, dy) ← match sg.header.referred with
            | [n] => match store.lookup n with
              | some b => pure (b, (0 : Int), (0 : Int))
              | none => throw s!"referred region {n} missing"
            | [] =>
              let crop := (Bitmap.alloc hdr.region.width hdr.region.height false).combine page
                (-(hdr.region.x : Int)) (-(hdr.region.y : Int)) .replace
              pure (crop, (0 : Int), (0 : Int))
            | _ => throw "several referred segments"
          match Refine.decodeRegion Limits.default hdr ref dx dy r with
          | .ok (b, _) => pure (b, hdr.region)
          | .error _ => throw s!"refinement region {sg.header.number}"
        | .error _ => throw "refinement header"
    if ty == .intermediateGeneric || ty == .intermediateRefine then
      store := (sg.header.number, b) :: store
    else
      page := page.combine b ri.x ri.y ri.op
  return page

/-- Decodes the hayro refinement streams and compares them with `truchet`. -/
def corpusCheck : IO Nat := do
  let dir : System.FilePath := "corpus/files/hayro-jbig2/hayro-jbig2/tests/streams"
  if !(← dir.pathExists) then
    IO.println "  refine: corpus/files absent, hayro refinement streams skipped"
    return 0
  let mut f := 0
  -- the truchet raster from jbig2dec, when installed
  let genPath := dir / "generic_template0.jbig2"
  let (h, tmp) ← IO.FS.createTempFile
  h.flush
  let out ← (some <$> IO.Process.output
      { cmd := "jbig2dec", args := #["-t", "pbm", "-o", tmp.toString, genPath.toString] })
    <|> pure none
  let oracle ← match out with
    | some o =>
      if o.exitCode == 0 then
        let raster := pbmRaster (← IO.FS.readBinFile tmp)
        f := f + (← expect "jbig2dec truchet hash" (fnv1a raster == expectedTruchet))
        pure (some raster)
      else
        IO.println "  refine: jbig2dec failed, live comparison skipped"
        pure none
    | none =>
      IO.println "  refine: jbig2dec not installed, live comparison skipped"
      pure none
  try IO.FS.removeFile tmp catch _ => pure ()
  let mut ok := 0
  for name in corpusStreams do
    let data ← IO.FS.readBinFile (dir / s!"{name}.jbig2")
    let t0 ← IO.monoMsNow
    let res ← force fun _ => decodeStream data
    let t1 ← IO.monoMsNow
    match res with
    | .error e => f := f + (← expect s!"{name}: {e}" false)
    | .ok page =>
      let raster := page.pbm
      let good := fnv1a raster == expectedTruchet &&
        (match oracle with | some o => o == raster | none => true)
      if good then ok := ok + 1
      f := f + (← expect s!"{name}: page = truchet (FNV-1a {fnv1a raster}, {t1 - t0} ms)" good)
  IO.println s!"  refine: {ok}/{corpusStreams.length} hayro refinement streams = truchet\
    {if oracle.isSome then " (= jbig2dec on generic_template0)" else ""}"
  return f

/-! ## Suite -/

/-- Runs the suite; returns the number of failures. -/
def run : IO Nat := do
  let n := ((← IO.getEnv "JBIG2_REFINE_CASES").bind String.toNat?).getD 200
  let mut f := 0
  let mut s : UInt64 := 0x4242
  let mut ok := 0
  let mut nones := 0
  let mut fast := 0
  let t0 ← IO.monoMsNow
  for i in [0:n] do
    let (c, s') := genCase i s
    s := s'
    if c.fast then fast := fast + 1
    match runCase c with
    | 0 => ok := ok + 1
    | 1 => nones := nones + 1
    | _ => f := f + (← expect s!"random case {i}: {c.desc}" false)
  let t1 ← IO.monoMsNow
  IO.println s!"  refine: random data {ok} agree ({fast} fast path), {nones} both refuse, \
    {f} differ ({t1 - t0} ms)"
  let mut encOk := 0
  let mut withImp := 0
  let mut encFast := 0
  for i in [0:n / 4 + 6] do
    let ((c, imp), s') := genEncoded i s
    s := s'
    if imp then withImp := withImp + 1
    if c.fast then encFast := encFast + 1
    if runCase c == 0 then encOk := encOk + 1
    else f := f + (← expect s!"encoded case {i}: {c.desc}" false)
  let t2 ← IO.monoMsNow
  IO.println s!"  refine: encoded regions {encOk} decode back ({encFast} fast path, {withImp} \
    with implicit pixels) ({t2 - t1} ms)"
  for (c, want) in edgeCases do
    f := f + (← expect s!"edge case {c.desc}" (runCase c == want))
  f := f + (← regionChecks)
  f := f + (← corpusCheck)
  return f

end JBIG2.Tests.Refine
