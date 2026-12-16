import JBIG2.Mmr
import JBIG2.File
import JBIG2.SegmentData
import JBIG2Spec.Mmr
import JBIG2Encode.Mmr

/-!
# Tests: fast MMR decoder = spec (task 3.8a)

Plan.md §4 (C7), §5.2 "MMR", §8; T.88 6.2.6, ITU-T T.6 (secondary sources only, see
`JBIG2Spec/Mmr.lean`). The fast decoder `JBIG2.Mmr.decode` is compared with
`JBIG2.Spec.Mmr.decode` on the bits of the same bytes (`bitsOfList`): the same bitmap (via
`Bitmap.toSpec`) and the same remaining bits (the fast reader's byte position), or the same
error (kind, stage, `a`, `b`; the fast offset is the spec's plus the start position).

1. **Encoded bitmaps** (`JBIG2_MMR_CASES`, default 240): random bitmaps (width 0–80, height
   0–12; one case in 8 wide rows up to 3000 pixels for make-up and extended make-up codes)
   in three row styles — random pixels of a random density, random runs (one in 8 long),
   the previous row shifted by −3…3 with a few pixels flipped (vertical modes) — encoded
   by `JBIG2.Encode.Mmr.encodeBytes` with and without `EOFB`, after 0–3 random bytes and
   before 0–4 random trailing bytes. Both decoders must also return the original bitmap.
2. **Mutated encodings** (as many): an encoding with 1–4 bits flipped, or cut short.
3. **Garbage** (as many): random bytes (uniform, zero-heavy or `0xFF`-heavy) as a random
   small region; both decoders agree, success or error.
4. `peekPad` = `BitReader.peekBitsPad` for every width up to 25 at random positions.
5. Limits: an oversized region is refused before allocating (`limitExceeded`).
6. **Corpus** (skipped when `corpus/files` is absent): the MMR generic regions of serenity
   `bitmap-mmr.jbig2` (399 × 400), hayro `generic_mmr.jbig2` (163 × 109),
   `generic_unknown_length_mmr.jbig2` (row count 109 from the trailing 4 bytes; the region
   information says 150) and artifex `042_3.jb2` (1728 × 2339). Each raster's FNV-1a-64
   must equal that of `jbig2dec 0.20 -t pbm` (computed 2026-12-16; the regions are whole
   pages at (0, 0) on white pages), and when `jbig2dec` is installed the raster is
   compared with its output byte for byte. The spec decoder is run on the three small
   regions too (on `042_3` only with `JBIG2_MMR_SPEC_BIG=1`: lists are slow).
-/

namespace JBIG2.Tests.Mmr

open JBIG2

/-- Runs one named check, printing a line on failure; returns 1 on failure, 0 on success. -/
def expect (name : String) (ok : Bool) : IO Nat := do
  if ok then return 0
  IO.eprintln s!"  FAIL mmr: {name}"
  return 1

/-! ## Random generator -/

/-- One splitmix64 step: the output word and the next state. -/
def splitmix (s : UInt64) : UInt64 × UInt64 :=
  let s := s + 0x9E3779B97F4A7C15
  let z := (s ^^^ (s >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  (z ^^^ (z >>> 31), s)

/-- A pseudo-random value below `m` (`m > 0`; 0 when `m = 0`) and the next state. -/
def below (s : UInt64) (m : Nat) : Nat × UInt64 :=
  let (z, s) := splitmix s
  ((z >>> 11).toNat % max m 1, s)

/-- `n` random bytes; `mode` 0 uniform, 1 mostly zero, 2 mostly `0xFF`. -/
def randBytes (mode : Nat) : Nat → UInt64 → List UInt8 → List UInt8 × UInt64
  | 0, s, acc => (acc, s)
  | n + 1, s, acc =>
    let (r, s) := below s 4
    let (v, s) := below s 256
    let v : UInt8 := if mode == 1 && r != 0 then 0 else if mode == 2 && r != 0 then 0xFF
      else UInt8.ofNat v
    randBytes mode n s (v :: acc)

/-- `n` random pixels, black with probability `dens / 16`. -/
def randPixels (dens : Nat) : Nat → UInt64 → List Bool → List Bool × UInt64
  | 0, s, acc => (acc, s)
  | n + 1, s, acc =>
    let (r, s) := below s 16
    randPixels dens n s (decide (r < dens) :: acc)

/-- Alternating runs (white first) until `left` pixels are produced; a run is 1–8 pixels,
or (one in 8) up to the whole row. `fuel` bounds the runs. -/
def randRuns (w : Nat) : (fuel left : Nat) → Bool → UInt64 → List Bool → List Bool × UInt64
  | 0, left, _, s, acc => (acc ++ List.replicate left false, s)
  | fuel + 1, left, col, s, acc =>
    if left = 0 then (acc, s)
    else
      let (r, s) := below s 8
      let (n, s) := if r == 0 then below s (w + 1) else below s 8
      let n := min (n + 1) left
      randRuns w fuel (left - n) (!col) s (acc ++ List.replicate n col)

/-- The previous row shifted by `sh` (`-3…3`) with up to two pixels flipped. -/
def shifted (prev : List Bool) (s : UInt64) : List Bool × UInt64 :=
  let w := prev.length
  let (sh, s) := below s 7
  let row := (List.range w).map fun (x : Nat) =>
    let src : Int := (x : Int) - ((sh : Int) - 3)
    if src < 0 then false else prev.getD src.toNat false
  let (f1, s) := below s (w + 1)
  let (f2, s) := below s (2 * w + 1)
  let row := row.mapIdx fun i p => if i == f1 || i == f2 then !p else p
  (row, s)

/-- One random row of width `w` in style `st` (0 pixels, 1 runs, 2 shifted previous row). -/
def genRow (st dens w : Nat) (prev : List Bool) (s : UInt64) : List Bool × UInt64 :=
  match st with
  | 0 => randPixels dens w s []
  | 1 => randRuns w w w false s []
  | _ => shifted prev s

/-- `h` random rows of width `w`, each style chosen per row from `styles`. -/
def genRows (styles dens w : Nat) : (h : Nat) → List Bool → UInt64 → List (List Bool) ×
    UInt64
  | 0, _, s => ([], s)
  | h + 1, prev, s =>
    let (st, s) := below s 3
    let st := if styles < 3 then styles else st
    let (row, s) := genRow st dens w prev s
    let (rows, s) := genRows styles dens w h row s
    (row :: rows, s)

/-- A random bitmap (widths 0–80 or, one in 8, wide up to 3000 with few rows). -/
def genBitmap (s : UInt64) : Spec.Bitmap × UInt64 :=
  let (wide, s) := below s 8
  let (w, s) := if wide == 0 then below s 3001 else below s 81
  let (h, s) := if wide == 0 then below s 4 else below s 13
  let (styles, s) := below s 4
  let (dens, s) := below s 17
  let (rows, s) := genRows styles dens w h (List.replicate w false) s
  (⟨w, h, rows⟩, s)

/-! ## One comparison -/

/-- The outcome of a comparison: `0` both decode alike, `1` both refuse alike, `2` they
differ. -/
def compare (w h : Nat) (pre body : List UInt8) (expected : Option Spec.Bitmap) : Nat :=
  let data := pack (pre ++ body)
  match (Reader.ofByteArray data .mmr).skip pre.length with
  | .error _ => 2
  | .ok r =>
    let bits := bitsOfList body
    match Mmr.decode Limits.default w h r, Spec.Mmr.decode w h bits with
    | .ok (bm, r'), .ok (sb, rest) =>
      if bm.toSpec == sb && rest == bits.drop (8 * (r'.pos - pre.length)) &&
          pre.length ≤ r'.pos && r'.stage == .mmr &&
          (match expected with | some e => e == sb | none => true) then 0 else 2
    | .error e, .error e' => if e == { e' with offset := e'.offset + pre.length } then 1 else 2
    | _, _ => 2

/-- Flips bit `i` of a byte list. -/
def flipBit (l : List UInt8) (i : Nat) : List UInt8 :=
  l.mapIdx fun j v => if j == i / 8 then v ^^^ ((0x80 : UInt8) >>> (i % 8).toUInt8) else v

/-- Flips `n` random bits. -/
def flipBits (l : List UInt8) : Nat → UInt64 → List UInt8 × UInt64
  | 0, s => (l, s)
  | n + 1, s =>
    let (i, s) := below s (8 * l.length)
    flipBits (flipBit l i) n s

/-! ## Random suites -/

/-- A test case: region size, bytes before, coded bytes, expected bitmap. -/
structure Case where
  /-- Width. -/
  w : Nat
  /-- Height. -/
  h : Nat
  /-- Bytes before the coded data (the reader starts after them). -/
  pre : List UInt8
  /-- The coded data (and anything after it). -/
  body : List UInt8
  /-- The bitmap both decoders must return, when known. -/
  expected : Option Spec.Bitmap

/-- An encoded random bitmap (`kind` 0), a mutated one (`kind` 1) or garbage (`kind` 2). -/
def genCase (kind : Nat) (s : UInt64) : Case × UInt64 :=
  let (np, s) := below s 4
  let (pre, s) := randBytes 0 np s []
  match kind with
  | 0 | 1 =>
    let (b, s) := genBitmap s
    let (eofb, s) := below s 2
    let (nt, s) := below s 5
    let (tail, s) := randBytes 0 nt s []
    let enc := Encode.Mmr.encodeBytes b (eofb == 1)
    if kind == 0 then (⟨b.width, b.height, pre, enc ++ tail, some b⟩, s)
    else
      let (cut, s) := below s 3
      if cut == 0 then
        let (k, s) := below s (enc.length + 1)
        (⟨b.width, b.height, pre, enc.take k, none⟩, s)
      else
        let (n, s) := below s 4
        let (body, s) := flipBits (enc ++ tail) (n + 1) s
        (⟨b.width, b.height, pre, body, none⟩, s)
  | _ =>
    let (w, s) := below s 41
    let (h, s) := below s 7
    let (mode, s) := below s 3
    let (n, s) := below s 24
    let (body, s) := randBytes mode n s []
    (⟨w, h, pre, body, none⟩, s)

/-- Runs `n` cases of a kind; returns (decoded alike, refused alike, failures). -/
def runKind (name : String) (kind n : Nat) (s0 : UInt64) : IO (Nat × Nat × Nat) := do
  let mut s := s0
  let mut ok := 0
  let mut err := 0
  let mut f := 0
  for i in [0:n] do
    let (c, s') := genCase kind s
    s := s'
    match compare c.w c.h c.pre c.body c.expected with
    | 0 => ok := ok + 1
    | 1 =>
      err := err + 1
      if kind == 0 then f := f + (← expect s!"{name} {i}: {c.w}x{c.h} refused" false)
    | _ => f := f + (← expect s!"{name} {i}: {c.w}x{c.h} pre {c.pre.length} \
        body {c.body.length} differ" false)
  return (ok, err, f)

/-- `peekPad` = `peekBitsPad` (widths 0–25) at random positions of random short buffers. -/
def peekCheck (n : Nat) (s0 : UInt64) : IO Nat := do
  let mut s := s0
  let mut f := 0
  for _ in [0:n] do
    let (len, s1) := below s 7
    let (bytes, s2) := randBytes 0 len s1 []
    let (pos, s3) := below s2 (8 * len + 1)
    s := s3
    match (BitReader.ofByteArray (pack bytes) .mmr).skipBits pos with
    | .error _ => f := f + 1
    | .ok b =>
      for k in [0:26] do
        if Mmr.peekPad b k != b.peekBitsPad k then
          f := f + (← expect s!"peekPad {bytes} at {pos}, {k} bits" false)
  return f

/-! ## Corpus -/

/-- FNV-1a 64 of a byte array. -/
def fnv1a (d : ByteArray) : UInt64 :=
  d.foldl (fun h b => (h ^^^ b.toUInt64) * 0x100000001b3) 0xcbf29ce484222325

/-- Forces a pure computation inside `IO` (so that the clock brackets it). -/
@[noinline] def force {α : Type} (f : Unit → α) : IO α := pure (f ())

/-- The PBM P4 raster of a file written by `jbig2dec -t pbm` (after the three header
fields). -/
def pbmRaster (d : ByteArray) : ByteArray :=
  let rec go (i nl : Nat) (fuel : Nat) : Nat :=
    match fuel with
    | 0 => i
    | fuel + 1 =>
      if nl == 2 then i
      else if h : i < d.size then go (i + 1) (if d[i] == 10 then nl + 1 else nl) fuel
      else i
  d.extract (go 0 0 64) d.size

/-- A corpus region: path, expected size, FNV-1a-64 of the jbig2dec raster, and whether the
spec decoder is run on it by default. -/
structure CorpusRegion where
  /-- Path from the repository root. -/
  path : String
  /-- Expected width. -/
  w : Nat
  /-- Expected height (rows decoded). -/
  h : Nat
  /-- FNV-1a-64 of `jbig2dec 0.20 -t pbm` output's raster. -/
  hash : UInt64
  /-- Run the spec decoder too (small regions). -/
  spec : Bool

/-- The corpus regions (hashes from `jbig2dec 0.20 -t pbm`, 2026-12-16). -/
def corpusRegions : List CorpusRegion :=
  [ ⟨"corpus/files/serenity/Tests/LibGfx/test-inputs/jbig2/bitmap-mmr.jbig2", 399, 400,
      0xa559fc277eb2f538, true⟩,
    ⟨"corpus/files/hayro-jbig2/hayro-jbig2/tests/streams/generic_mmr.jbig2", 163, 109,
      0x4a9aab9cabdfdf0b, true⟩,
    ⟨"corpus/files/hayro-jbig2/hayro-jbig2/tests/streams/generic_unknown_length_mmr.jbig2",
      163, 109, 0x4a9aab9cabdfdf0b, true⟩,
    ⟨"corpus/files/artifex-tests/jbig2/042_3.jb2", 1728, 2339, 0xb9938e718432f9e7, false⟩ ]

/-- Big-endian 32-bit value at `i` (0 past the end). -/
def be32At (d : ByteArray) (i : Nat) : Nat :=
  (List.range 4).foldl (fun a k => 256 * a + (d.data.getD (i + k) 0).toNat) 0

/-- Decodes the MMR generic region of a corpus file and compares it with jbig2dec (and the
spec decoder). -/
def corpusOne (c : CorpusRegion) (specBig : Bool) : IO Nat := do
  let path : System.FilePath := c.path
  if !(← path.pathExists) then
    IO.println s!"  mmr: {c.path} absent, skipped"
    return 0
  let data ← IO.FS.readBinFile path
  let inp : Input := { main := data }
  let some seg := (match parseFile Limits.default data with
      | .ok pf => pf.segments.toList.find? fun (sg : Segment) =>
          sg.header.type == SegmentType.immediateGeneric ||
          sg.header.type == SegmentType.immediateLosslessGeneric
      | .error _ => none)
    | expect s!"{c.path}: parse / find the generic region" false
  let .ok r := inp.dataReader seg | expect s!"{c.path}: data reader" false
  let .ok (hdr, r) := parseGenericRegionHeader r | expect s!"{c.path}: region header" false
  if !hdr.flags.mmr then return (← expect s!"{c.path}: MMR flag" false)
  -- 7.2.7: an unknown-length region takes its row count from the last 4 bytes
  let unknown := seg.header.dataLength.isNone
  let h := if unknown then be32At data (seg.dataStart + seg.dataLen - 4) else hdr.region.height
  let w := hdr.region.width
  let t0 ← IO.monoMsNow
  let res ← force fun _ => Mmr.decode Limits.default w h r
  let t1 ← IO.monoMsNow
  let .ok (b, r') := res | expect s!"{c.path}: decode" false
  let raster := b.pbm
  IO.println s!"  mmr: {(c.path.splitOn "/").getLast?.getD ""} {b.width}x{b.height}\
    {if unknown then s!" (unknown length, region info height {hdr.region.height})" else ""} \
    decoded in {t1 - t0} ms, {r'.pos - r.pos} of {r.stop - r.pos} bytes"
  let mut f := 0
  f := f + (← expect s!"{c.path}: size" (b.width == c.w && b.height == c.h))
  f := f + (← expect s!"{c.path}: FNV-1a {fnv1a raster} = {c.hash}" (fnv1a raster == c.hash))
  if c.spec || specBig then
    let body := (data.extract r.pos r.stop).data.toList
    let t2 ← IO.monoMsNow
    let sres ← force fun _ => Spec.Mmr.decode w h (bitsOfList body)
    let t3 ← IO.monoMsNow
    match sres with
    | .ok (sb, rest) =>
      f := f + (← expect s!"{c.path}: fast = spec"
        (b.toSpec == sb && rest.length == 8 * (r.stop - r'.pos)))
      IO.println s!"  mmr: spec decoder agrees ({t3 - t2} ms)"
    | .error _ => f := f + (← expect s!"{c.path}: spec decode" false)
  let (hd, tmp) ← IO.FS.createTempFile
  hd.flush
  let out ← (some <$> IO.Process.output
      { cmd := "jbig2dec", args := #["-t", "pbm", "-o", tmp.toString, path.toString] })
    <|> pure none
  match out with
  | some o =>
    if o.exitCode == 0 then
      let ref ← IO.FS.readBinFile tmp
      f := f + (← expect s!"{c.path}: raster = jbig2dec -t pbm" (pbmRaster ref == raster))
    else IO.println "  mmr: jbig2dec failed, comparison skipped"
  | none => IO.println "  mmr: jbig2dec not installed, comparison skipped"
  try IO.FS.removeFile tmp catch _ => pure ()
  return f

/-! ## Suite -/

/-- The kind is `limitExceeded`. -/
def isLimit : ErrorKind → Bool
  | .limitExceeded _ => true
  | _ => false

/-- An oversized region is refused with `limitExceeded` (before anything is allocated). -/
def oversizedRefused : Bool :=
  match Mmr.decode Limits.default 4000000000 4000000000 (Reader.ofByteArray (pack [0x80]) .mmr) with
  | .error e => isLimit e.kind
  | .ok _ => false

/-- Check both required-marker paths from two bytes into the buffer, including the exact
offset on failure and preservation of the byte tail on success. -/
private def terminated (w : Nat) (body : List UInt8) (want : Except Error (Bool × List UInt8)) :
    Bool :=
  match (Reader.ofByteArray (pack ([0xAA, 0x55] ++ body))).skip 2 with
  | .error _ => false
  | .ok r =>
    match Mmr.decodeTerminated Limits.default w 1 r,
        Spec.Mmr.decodeTerminated w 1 (bitsOfList body), want with
    | .ok (bm, r'), .ok (sb, rest), .ok (pixel, tail) =>
      bm.toSpec == sb && sb == ⟨w, 1, [List.replicate w pixel]⟩ && rest == bitsOfList tail &&
        r'.pos + tail.length == r.stop && r'.stage == r.stage && r'.data == r.data &&
        r'.stop == r.stop
    | .error e, .error se, .error err =>
      se == err && e == { err with offset := err.offset + 2 }
    | _, _, _ => false

/-- EOFB starts at the next bit, before any alignment padding. -/
private def markerChecks : IO Nat := do
  let white : List UInt8 := [0x80, 0x08, 0x00, 0x80]
  let black : List UInt8 := [0x26, 0xA1, 0, 4, 0, 0x40]
  let mut f := 0
  f := f + (← expect "EOFB after one bit"
    (terminated 1 (white ++ [0xAB]) (.ok (false, [0xAB]))))
  f := f + (← expect "EOFB leaves delimiter and row count"
    (terminated 10 (black ++ [0, 0, 0, 0, 0, 1]) (.ok (true, [0, 0, 0, 0, 0, 1]))))
  for n in [1, 2, 3] do
    f := f + (← expect s!"short EOFB ({n} bytes)"
      (terminated 1 (white.take n) (.error (Error.truncated .mmr 0))))
  f := f + (← expect "absent EOFB after 18 bits"
    (terminated 10 (black.take 3) (.error (Error.truncated .mmr 2))))
  f := f + (← expect "wrong last EOFB bit"
    (terminated 10 [0x26, 0xA1, 0, 4, 0, 0] (.error (Error.malformed .mmr 2 (a := 6)))))
  f := f + (← expect "alignment before EOFB rejected"
    (terminated 1 [0x80, 0, 0x10, 1] (.error (Error.malformed .mmr 0 (a := 6)))))
  f := f + (← expect "optional decoder accepts omitted EOFB"
    (compare 10 1 [0xAA, 0x55] (black.take 3) (some ⟨10, 1, [List.replicate 10 true]⟩) == 0))
  f := f + (← expect "required EOFB decoder checks limits first"
    (match Mmr.decodeTerminated Limits.default 4000000000 1 (Reader.ofByteArray (pack [])) with
    | .error e => isLimit e.kind
    | .ok _ => false))
  return f

/-- Runs the suite; returns the number of failures. -/
def run : IO Nat := do
  let n := ((← IO.getEnv "JBIG2_MMR_CASES").bind String.toNat?).getD 240
  let specBig := (← IO.getEnv "JBIG2_MMR_SPEC_BIG") == some "1"
  let mut f ← markerChecks
  let t0 ← IO.monoMsNow
  let (ok0, e0, f0) ← runKind "encoded" 0 n 0x4d4d52
  let t1 ← IO.monoMsNow
  IO.println s!"  mmr: encoded bitmaps {ok0} decode back alike, {e0} refused, {f0} differ \
    ({t1 - t0} ms)"
  let (ok1, e1, f1) ← runKind "mutated" 1 n 0x6d7574
  let t2 ← IO.monoMsNow
  IO.println s!"  mmr: mutated encodings {ok1} decode alike, {e1} refused alike, {f1} differ \
    ({t2 - t1} ms)"
  let (ok2, e2, f2) ← runKind "garbage" 2 n 0x676172
  let t3 ← IO.monoMsNow
  IO.println s!"  mmr: garbage {ok2} decode alike, {e2} refused alike, {f2} differ \
    ({t3 - t2} ms)"
  f := f + f0 + f1 + f2
  f := f + (← peekCheck (n / 2 + 10) 0x7065656b)
  -- Limits: refused before allocating.
  f := f + (← expect "oversized region refused" oversizedRefused)
  for c in corpusRegions do
    f := f + (← corpusOne c specBig)
  return f

end JBIG2.Tests.Mmr
