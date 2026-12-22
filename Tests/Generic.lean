import JBIG2.Generic
import JBIG2.File
import JBIG2Spec.Generic
import JBIG2Spec.MQ
import JBIG2Encode.MQ

/-!
# Tests: fast generic region decoder = spec (task 3.4)

Plan.md §4 (C6), §5.2 "Generic regions", §8; T.88 6.2.5 (secondary sources only, see
`JBIG2Spec/Generic.lean`).

1. **Random data** (`N` cases, `JBIG2_GENERIC_CASES`, default 160): a splitmix64 generator
   draws a template (0–3 or extended), nominal or random admissible AT pixels (rows up to 8
   above, columns ±12, sometimes far left down to −200; one case in 16 adds an inadmissible
   AT pixel, which both decoders must refuse), TPGDON on/off, a skip mask (one case in 5,
   of a random size), a width 1–40 (any residue mod 8) and a height 1–40, random MQ data
   bytes (uniform or `0xFF`-heavy, inside a larger buffer) and **random initial contexts**
   (contexts are continued in, as for symbol dictionaries). `JBIG2.Generic.decode` and
   `Spec.Generic.decode` must give the same bitmap (via `Bitmap.toSpec`), the same MQ
   registers and byte pointer, and the same contexts. The context count is `2 ^ bits` of the
   template when the region is small or the template has ≤ 13 bits, else 4096 or 300
   (indices past the end read state 0 and are never written, on both sides): the spec's
   contexts are a list, so 2¹⁶ contexts cost ~1 ms per decision.
2. **Encoded bitmaps**: a random bitmap encoded with the spec's contexts
   (`Encode.MQ.encodeFresh`) decodes back to itself through the fast decoder (and the spec
   comparison of 1. holds), every template, nominal and random AT. Richer pixel patterns
   than random data.
3. **Edge cases**: zero width/height, width 1, all invalid flag combinations.
4. **Corpus** (skipped when `corpus/files` is absent): the generic region of
   `artifex-tests/jbig2/042_1.jb2` (template 0, nominal AT, 1728 × 2339, the whole page,
   default pixel 0) through `decodeRegion`; its raster's FNV-1a-64 must be
   `0xb9938e718432f9e7` (computed from `jbig2dec 0.20 -t pbm`, 2026-12-16, 371 671 black
   pixels), and, when `jbig2dec` is installed, its raster must equal jbig2dec's output
   byte for byte. The decode time is printed (interpreted under `lake env lean --run`,
   compiled under `lake exe tests`).
-/

namespace JBIG2.Tests.Generic

open JBIG2
open JBIG2.MQ (Dec)

/-- Runs one named check, printing a line on failure; returns 1 on failure, 0 on success. -/
def expect (name : String) (ok : Bool) : IO Nat := do
  if ok then return 0
  IO.eprintln s!"  FAIL generic: {name}"
  return 1

/-! ## Random generator -/

/-- One splitmix64 step: the output word and the next state. -/
def splitmix (s : UInt64) : UInt64 × UInt64 :=
  let s := s + 0x9E3779B97F4A7C15
  let z := (s ^^^ (s >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  (z ^^^ (z >>> 31), s)

/-- A pseudo-random value below `m` (`m > 0`) and the next state. -/
def below (s : UInt64) (m : Nat) : Nat × UInt64 :=
  let (z, s) := splitmix s
  ((z >>> 11).toNat % max m 1, s)

/-- `n` random bytes (`0xFF` with probability `ff / 16`). -/
def randBytes (ff : Nat) : Nat → UInt64 → List UInt8 → List UInt8 × UInt64
  | 0, s, acc => (acc, s)
  | n + 1, s, acc =>
    let (r, s) := below s 16
    let (v, s) := below s 256
    randBytes ff n s ((if r < ff then 0xFF else UInt8.ofNat v) :: acc)

/-- `n` random packed context states (index < 47, any MPS). -/
def randCx : Nat → UInt64 → List UInt8 → List UInt8 × UInt64
  | 0, s, acc => (acc, s)
  | n + 1, s, acc =>
    let (v, s) := below s 94
    randCx n s (UInt8.ofNat v :: acc)

/-- Sets pixels `i, i+1, …` (`n` of them, raster order) of `b` black with probability
`dens / 16`. -/
def fillRandom (dens : Nat) : Nat → Nat → Bitmap → UInt64 → Bitmap × UInt64
  | 0, _, b, s => (b, s)
  | n + 1, i, b, s =>
    let (r, s) := below s 16
    let w := max b.width 1
    fillRandom dens n (i + 1) (b.set (i % w) (i / w) (r < dens)) s

/-- A random `w × h` bitmap of density `dens / 16`. -/
def randBitmap (w h dens : Nat) (s : UInt64) : Bitmap × UInt64 :=
  fillRandom dens (w * h) 0 (Bitmap.alloc w h false) s

/-- A random admissible AT pixel: a row 0–8 above, columns −12…12 (left only in the current
row); one in 16 far to the left (−128…−200). -/
def randAT (s : UInt64) : ATPixel × UInt64 :=
  let (dy, s) := below s 9
  let (far, s) := below s 16
  let (dx, s) := below s (if far == 0 then 73 else if dy == 0 then 12 else 25)
  let x : Int := if far == 0 then -128 - (dx : Int) else if dy == 0 then -1 - (dx : Int)
    else (dx : Int) - 12
  (⟨x, -(dy : Int)⟩, s)

/-- `n` random admissible AT pixels. -/
def randATs : Nat → UInt64 → List ATPixel → List ATPixel × UInt64
  | 0, s, acc => (acc, s)
  | n + 1, s, acc =>
    let (a, s) := randAT s
    randATs n s (a :: acc)

/-- Template `k` (0–3, 4 = extended) as GBTEMPLATE, EXTTEMPLATE and spec template. -/
def templ (k : Nat) : Nat × Bool × Spec.Generic.Template :=
  match k with
  | 0 => (0, false, .t0) | 1 => (1, false, .t1) | 2 => (2, false, .t2) | 3 => (3, false, .t3)
  | _ => (0, true, .ext)

/-! ## Comparing the fast decoder with the spec -/

/-- The spec state of a packed context byte. -/
def stateOf (b : UInt8) : Spec.MQ.CxState := ⟨b.toNat / 2, b.toNat % 2 == 1⟩

/-- Registers agree (`pos` relative to the segment start). -/
def regsAgree (start : Nat) (d : Dec) (s : Spec.MQ.State) : Bool :=
  d.c.toNat == s.C && d.a.toNat == s.A && d.ct.toNat == s.CT && d.pos ≥ start &&
    d.pos - start == s.pos

/-- Every context agrees. -/
def allCxAgree (cx : ByteArray) (sc : Spec.MQ.Contexts) : Bool :=
  cx.size == sc.length && (cx.data.toList.zip sc).all fun (b, st) => stateOf b == st

/-- One comparison case. -/
structure Case where
  /-- The fast parameters (the spec gets `p.toSpec`). -/
  p : Generic.Params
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
  s!"T{c.p.gbTemplate}{if c.p.ext then "ext" else ""} {c.p.width}x{c.p.height} " ++
  s!"tpgdon={c.p.tpgdon} skip={c.p.skip.isSome} at={repr c.p.atPixels} " ++
  s!"cx={c.cx.length} data={c.data.length}"

/-- Outcome of a case: `0` agree with a bitmap, `1` agree on `none`, `2` disagree. -/
def runCase (c : Case) : Nat :=
  let buf : ByteArray := ⟨(c.pre ++ c.data ++ [0x5A, 0xFF]).toArray⟩
  let start := c.pre.length
  let d0 := Dec.init buf start (start + c.data.length) ⟨c.cx.toArray⟩
  let s0 := Spec.MQ.initdec c.data
  match Generic.decode c.p d0, Spec.Generic.decode c.p.toSpec s0 (c.cx.map stateOf) with
  | none, none => 1
  | some (b, d), some (sb, s, scx) =>
    let exp := match c.expected with
      | none => true
      | some e => b.toSpec == e.toSpec
    if b.toSpec == sb && regsAgree start d s && allCxAgree d.cx scx && exp then 0 else 2
  | _, _ => 2

/-- A random case (`i` selects the template and the options). -/
def genCase (i : Nat) (s : UInt64) : Case × UInt64 :=
  let (k, s) := below s 5
  let (gb, ext, t) := templ k
  let (nom, s) := below s 2
  let (ats, s) := if nom == 0 then (t.nominalAT, s) else randATs t.atCount s []
  let (bad, s) := below s 16
  let (badPos, s) := below s ats.length
  let ats := if bad == 0 then ats.set badPos ⟨(i % 3 : Nat), 0⟩ else ats
  let (w, s) := below s 40
  let (h, s) := below s 40
  let w := w + 1
  let h := h + 1
  let (tp, s) := below s 2
  let (sk, s) := below s 5
  let (sw, s) := below s (w + 10)
  let (sh, s) := below s (h + 10)
  let (skb, s) := randBitmap sw sh 5 s
  let (len, s) := below s 60
  let (ff, s) := below s 3
  let (data, s) := randBytes (if ff == 0 then 6 else 0) len s []
  let (pre, s) := randBytes 0 (i % 4) s []
  let full := t.bits ≤ 13 || w * h ≤ 120
  let (alt, s) := below s 2
  let n := if full then t.contextCount else if alt == 0 then 4096 else 300
  let (cx, s) := randCx n s []
  ({ p := { width := w, height := h, gbTemplate := gb, ext, tpgdon := tp == 0, atPixels := ats,
            skip := if sk == 0 then some skb else none },
     data, pre, cx }, s)

/-- Decisions that make the spec decode `b` (raster order, spec contexts; no TPGDON/skip). -/
def pairsFor (offs : List (Int × Int)) (b : Spec.Bitmap) : List (Nat × Bool) :=
  (List.range b.height).flatMap fun y => (List.range b.width).map fun x =>
    (Spec.Generic.contextOf b x y offs, b.get x y)

/-- An encoded case: a random bitmap, encoded with the spec's contexts, fresh contexts. -/
def genEncoded (i : Nat) (s : UInt64) : Case × UInt64 :=
  let k := i % 5
  let (gb, ext, t) := templ k
  let (nom, s) := below s 2
  let (ats, s) := if nom == 0 then (t.nominalAT, s) else randATs t.atCount s []
  let small := t.bits > 13
  let (w, s) := below s (if small then 14 else 40)
  let (h, s) := below s (if small then 8 else 30)
  let w := w + 1
  let h := h + 1
  let (dens, s) := below s 3
  let (b, s) := randBitmap w h (match dens with | 0 => 2 | 1 => 8 | _ => 13) s
  let p : Generic.Params := { width := w, height := h, gbTemplate := gb, ext, atPixels := ats }
  let n := t.contextCount
  let data := match Generic.validate p with
    | some (_, offs) => JBIG2.Encode.MQ.encodeFresh n (pairsFor offs b.toSpec)
    | none => []
  ({ p, data, pre := [], cx := List.replicate n 0, expected := some b }, s)

/-! ## Corpus: 042_1.jb2 -/

/-- FNV-1a 64 of a byte array. -/
def fnv1a (d : ByteArray) : UInt64 :=
  d.foldl (fun h b => (h ^^^ b.toUInt64) * 0x100000001b3) 0xcbf29ce484222325

/-- Expected FNV-1a-64 of the 042_1 page raster (jbig2dec 0.20 `-t pbm`, header removed). -/
def expected0421 : UInt64 := 0xb9938e718432f9e7

/-- Forces a pure computation inside `IO` (so that the clock brackets it). -/
@[noinline] def force {α : Type} (f : Unit → α) : IO α := pure (f ())

/-- The PBM P4 raster of a file written by `jbig2dec -t pbm` (after the three header
fields). -/
def pbmRaster (d : ByteArray) : ByteArray :=
  -- header: "P4\n<w> <h>\n": skip to after the second newline
  let rec go (i nl : Nat) (fuel : Nat) : Nat :=
    match fuel with
    | 0 => i
    | fuel + 1 =>
      if nl == 2 then i
      else if h : i < d.size then go (i + 1) (if d[i] == 10 then nl + 1 else nl) fuel
      else i
  d.extract (go 0 0 64) d.size

/-- Decodes the generic region of 042_1.jb2 and compares it with jbig2dec. -/
def corpusCheck : IO Nat := do
  let path : System.FilePath := "corpus/files/artifex-tests/jbig2/042_1.jb2"
  if !(← path.pathExists) then
    IO.println "  generic: corpus/files absent, 042_1 skipped"
    return 0
  let data ← IO.FS.readBinFile path
  let inp : Input := { main := data }
  let some seg := (match parseFile Limits.default data with
      | .ok pf => pf.segments.toList.find? fun (sg : Segment) => sg.header.type == SegmentType.immediateGeneric
      | .error _ => none)
    | expect "042_1: parse / find the generic region" false
  let .ok r := inp.dataReader seg | expect "042_1: data reader" false
  let .ok (hdr, r) := parseGenericRegionHeader r | expect "042_1: region header" false
  let t0 ← IO.monoMsNow
  let res ← force fun _ => Generic.decodeRegion Limits.default hdr r
  let t1 ← IO.monoMsNow
  let .ok (b, _) := res | expect "042_1: decodeRegion" false
  let raster := b.pbm
  IO.println s!"  generic: 042_1 region {b.width}x{b.height} (T{hdr.flags.template}, \
    tpgdon={hdr.flags.tpgdon}) decoded in {t1 - t0} ms"
  let mut f := 0
  f := f + (← expect "042_1: size 1728x2339" (b.width == 1728 && b.height == 2339))
  f := f + (← expect s!"042_1: FNV-1a {fnv1a raster} = {expected0421}"
    (fnv1a raster == expected0421))
  -- jbig2dec at test time, when installed
  let (h, tmp) ← IO.FS.createTempFile
  h.flush
  let out ← (some <$> IO.Process.output
      { cmd := "jbig2dec", args := #["-t", "pbm", "-o", tmp.toString, path.toString] })
    <|> pure none
  match out with
  | some o =>
    if o.exitCode == 0 then
      let ref ← IO.FS.readBinFile tmp
      f := f + (← expect "042_1: raster = jbig2dec -t pbm" (pbmRaster ref == raster))
      IO.println "  generic: 042_1 compared with jbig2dec"
    else IO.println "  generic: jbig2dec failed, comparison skipped"
  | none => IO.println "  generic: jbig2dec not installed, comparison skipped"
  try IO.FS.removeFile tmp catch _ => pure ()
  return f

/-! ## Suite -/

/-- Edge cases: empty regions, invalid flag combinations (both decoders `none`). -/
def edgeCases : List Case :=
  let mk (w h gb : Nat) (ext : Bool) (ats : List ATPixel) : Case :=
    { p := { width := w, height := h, gbTemplate := gb, ext, atPixels := ats },
      data := [0x12, 0x34, 0x56], pre := [], cx := List.replicate 1024 0 }
  [ mk 0 0 0 false (Spec.Generic.Template.nominalAT .t0),
    mk 0 5 2 false [⟨2, -1⟩], mk 5 0 3 false [⟨2, -1⟩], mk 1 1 1 false [⟨3, -1⟩],
    mk 1 9 0 false (Spec.Generic.Template.nominalAT .t0),
    mk 4 4 4 false [⟨-1, 0⟩], mk 4 4 1 true [⟨-1, 0⟩], mk 4 4 0 false [⟨-1, 0⟩],
    mk 4 4 2 false [⟨0, 0⟩], mk 4 4 2 false [⟨5, 1⟩] ]

/-- Runs the suite; returns the number of failures. -/
def run : IO Nat := do
  let n := ((← IO.getEnv "JBIG2_GENERIC_CASES").bind String.toNat?).getD 160
  let mut f := 0
  let mut s : UInt64 := 0x3434
  let mut ok := 0
  let mut nones := 0
  let t0 ← IO.monoMsNow
  for i in [0:n] do
    let (c, s') := genCase i s
    s := s'
    match runCase c with
    | 0 => ok := ok + 1
    | 1 => nones := nones + 1
    | _ => f := f + (← expect s!"random case {i}: {c.desc}" false)
  let t1 ← IO.monoMsNow
  IO.println s!"  generic: random data {ok} agree, {nones} both refuse, {f} differ ({t1 - t0} ms)"
  let mut encOk := 0
  for i in [0:n / 4 + 5] do
    let (c, s') := genEncoded i s
    s := s'
    if runCase c == 0 then encOk := encOk + 1
    else f := f + (← expect s!"encoded case {i}: {c.desc}" false)
  let t2 ← IO.monoMsNow
  IO.println s!"  generic: encoded bitmaps {encOk} decode back ({t2 - t1} ms)"
  for c in edgeCases do
    if runCase c == 2 then f := f + (← expect s!"edge case {c.desc}" false)
  f := f + (← expect "edge: invalid flags refused" ((edgeCases.drop 5).all (runCase · == 1)))
  f := f + (← corpusCheck)
  return f

end JBIG2.Tests.Generic
