import JBIG2.Decode
import JBIG2Encode.Generic
import JBIG2Encode.Mmr
import JBIG2Encode.Segment
import JBIG2Encode.SegmentData

/-!
# Tests: the control procedure `JBIG2.decodeFile` (task 3.10)

Plan.md §5.2 "Segments and pages", §8; T.88 7.1, clause 8 (secondary sources only, see
`JBIG2/Decode.lean`).

1. **SHA-1** (`sha1`, FIPS 180-4), used by `lake exe page-dump --hash` for jbig2dec's
   `--hash` (SHA-1 over the concatenated page rasters, no headers, padding bits = the page's
   default pixel, `rasters`): the FIPS test vectors (empty, `abc`, the 56-byte two-block
   message, one million `a`s in the compiled run only).
2. **Hand-built files** (segment headers from `Encode.serialiseHeader`, data from the
   reference encoders): one page with an MQ and an MMR region; two pages (default pixel 0
   and 1) in the sequential and the random-access organisation; a striped page of unknown
   height built from an unknown-length MQ region, a known-length MMR region and two end of
   stripe segments (final height = last end row + 1); unsupported types (symbol dictionary
   0, intermediate generic region 36, a necessary unknown extension) → `unsupported` with
   the documented details; interleaved pages → `unsupported` stage `page`; a comment
   extension and a profiles segment are ignored; `Limits.maxDecodedBytes` is enforced.
3. **Corpus** (skipped when `corpus/files` is absent; run from the repository root): every
   `.jb2`/`.jbig2` of the `jbig2dec`, `artifex-tests`, `serenity` and `hayro-jbig2` groups
   whose segment types lie in `supportedTypes` is decoded by `decodeFile` and, when
   `jbig2dec` is installed (probed once with `--version`, Gotchas 3.c1), its pages as PBM
   files (concatenated) are compared byte for byte with `jbig2dec -t pbm -o`. Streams on
   `knownDeviations` do not fail the suite (3.9's findings). Interpreted, the corpus part is
   slow (minutes: the 1728×2339 `042_*` pages); use `runCorpusWith` with a name filter for
   interpreted checks. Compiled, it takes seconds.
-/

namespace JBIG2.Tests.Decode

open JBIG2

/-! ## SHA-1 (FIPS 180-4), for the jbig2dec-compatible hash -/

/-- Rotate a 32-bit word left by `n` (0 < n < 32). -/
def rotl (x : UInt32) (n : UInt32) : UInt32 := (x <<< n) ||| (x >>> (32 - n))

/-- The byte at `i`, 0 past the end. -/
def byteAt (d : ByteArray) (i : Nat) : UInt8 := d[i]?.getD 0

/-- The big-endian word at byte `i`. -/
def wordAt (d : ByteArray) (i : Nat) : UInt32 :=
  ((byteAt d i).toUInt32 <<< 24) ||| ((byteAt d (i + 1)).toUInt32 <<< 16) |||
    ((byteAt d (i + 2)).toUInt32 <<< 8) ||| (byteAt d (i + 3)).toUInt32

/-- One 64-byte block at offset `o` of `d` applied to the state `h`. -/
def sha1Block (d : ByteArray) (o : Nat) (h : UInt32 × UInt32 × UInt32 × UInt32 × UInt32) :
    UInt32 × UInt32 × UInt32 × UInt32 × UInt32 := Id.run do
  let mut w : Array UInt32 := Array.mkEmpty 80
  for t in [0:16] do w := w.push (wordAt d (o + 4 * t))
  for t in [16:80] do
    w := w.push (rotl (w[t - 3]?.getD 0 ^^^ w[t - 8]?.getD 0 ^^^ w[t - 14]?.getD 0 ^^^
      w[t - 16]?.getD 0) 1)
  let (h0, h1, h2, h3, h4) := h
  let mut a := h0
  let mut b := h1
  let mut c := h2
  let mut e4 := h3
  let mut e := h4
  for t in [0:80] do
    let (f, k) :=
      if t < 20 then ((b &&& c) ||| (~~~b &&& e4), (0x5A827999 : UInt32))
      else if t < 40 then (b ^^^ c ^^^ e4, (0x6ED9EBA1 : UInt32))
      else if t < 60 then ((b &&& c) ||| (b &&& e4) ||| (c &&& e4), (0x8F1BBCDC : UInt32))
      else (b ^^^ c ^^^ e4, (0xCA62C1D6 : UInt32))
    let tmp := rotl a 5 + f + e + k + w[t]?.getD 0
    e := e4
    e4 := c
    c := rotl b 30
    b := a
    a := tmp
  return (h0 + a, h1 + b, h2 + c, h3 + e4, h4 + e)

/-- Two lowercase hex digits of a byte. -/
def hexByte (b : UInt8) : String :=
  let d := fun (n : UInt8) => Char.ofNat (if n < 10 then 48 + n.toNat else 87 + n.toNat)
  String.ofList [d (b >>> 4), d (b &&& 15)]

/-- Eight lowercase hex digits of a word. -/
def hexWord (w : UInt32) : String :=
  hexByte (w >>> 24).toUInt8 ++ hexByte (w >>> 16).toUInt8 ++ hexByte (w >>> 8).toUInt8 ++
    hexByte w.toUInt8

/-- SHA-1 of a byte array, as 40 lowercase hex digits (FIPS 180-4 §6.1). -/
def sha1 (msg : ByteArray) : String := Id.run do
  let len := msg.size
  let mut d := msg.push 0x80
  while d.size % 64 != 56 do d := d.push 0
  let bits := 8 * len
  for i in [0:8] do d := d.push (UInt8.ofNat (bits >>> (8 * (7 - i))))
  let mut h : UInt32 × UInt32 × UInt32 × UInt32 × UInt32 :=
    (0x67452301, 0xEFCDAB89, 0x98BADCFE, 0x10325476, 0xC3D2E1F0)
  for k in [0:d.size / 64] do h := sha1Block d (64 * k) h
  let (h0, h1, h2, h3, h4) := h
  return hexWord h0 ++ hexWord h1 ++ hexWord h2 ++ hexWord h3 ++ hexWord h4

/-! ## Page rasters as jbig2dec writes them -/

/-- The rasters of every page, concatenated, as jbig2dec writes them (`Bitmap.pbm`, padding
bits = the page's default pixel); `jbig2dec --hash` prints `sha1` of this. -/
def rasters (pages : Array Page) : ByteArray :=
  pages.foldl (fun acc p => acc ++ p.bitmap.pbm p.defaultPixel) ByteArray.empty

/-- The PBM header of a page (`P4`, width, height). -/
def pbmHeader (p : Page) : ByteArray := s!"P4\n{p.bitmap.width} {p.bitmap.height}\n".toUTF8

/-- One page as a PBM file (P4), as jbig2dec writes it. -/
def pbmPage (p : Page) : ByteArray := pbmHeader p ++ p.bitmap.pbm p.defaultPixel

/-- Every page as a PBM file, concatenated: what `jbig2dec -t pbm -o` writes. -/
def pbmFile (pages : Array Page) : ByteArray :=
  pages.foldl (fun acc p => acc ++ pbmPage p) ByteArray.empty

/-- An error as one line of text (kind, stage, offset, a, b), for tools and reports. -/
def errorLine (e : Error) : String :=
  s!"{repr e.kind} stage {repr e.stage} offset {e.offset} a {e.a} b {e.b}"

/-! ## Test helpers -/

/-- Runs one named check, printing a line on failure; returns 1 on failure, 0 on success. -/
def expect (name : String) (ok : Bool) : IO Nat := do
  if ok then return 0
  IO.eprintln s!"  FAIL decode: {name}"
  return 1

/-- Whether a bitmap has width `w`, height `h` and pixels `f`. -/
def hasPixels (b : Bitmap) (w h : Nat) (f : Nat → Nat → Bool) : Bool :=
  b.width == w && b.height == h &&
    (List.range h).all fun y => (List.range w).all fun x => b.get x y == f x y

/-- The SHA-1 checks (FIPS 180-4 examples); `long` adds one million `a`s. -/
def sha1Checks (long : Bool) : IO Nat := do
  let mut f := 0
  f := f + (← expect "sha1 empty"
    (sha1 ByteArray.empty == "da39a3ee5e6b4b0d3255bfef95601890afd80709"))
  f := f + (← expect "sha1 abc" (sha1 "abc".toUTF8 == "a9993e364706816aba3e25717850c26c9cd0d89d"))
  f := f + (← expect "sha1 two blocks"
    (sha1 "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".toUTF8 ==
      "84983e441c3bd26ebaae4aa1f95129e5e54670f1"))
  if long then
    f := f + (← expect "sha1 million a"
      (sha1 ⟨Array.replicate 1000000 97⟩ == "34aa973cd4c4daa4f61eeb2bdbad27316534016f"))
  return f

/-- A segment: header (short form, no references unless given, retention bits 0) and data;
the data length is written as unknown (`0xFFFFFFFF`) when `unknownLen`. -/
def segHeader (num : Nat) (t : SegmentType) (page : Nat) (len : Option Nat)
    (refs : List Nat := []) : List UInt8 :=
  Encode.serialiseHeader
    { number := num, type := t, deferredNonRetain := false, pageAssocLong := false,
      longForm := false, retention := [false, false, false, false, false], referred := refs,
      page, dataLength := len }

/-- A segment of the sequential organisation: header then data. -/
def seg (num : Nat) (t : SegmentType) (page : Nat) (data : List UInt8)
    (unknownLen : Bool := false) (refs : List Nat := []) : List UInt8 × List UInt8 :=
  (segHeader num t page (if unknownLen then none else some data.length) refs, data)

/-- A file: header (sequential or random access, page count known), then the segments. -/
def mkFile (segs : List (List UInt8 × List UInt8)) (pages : Nat) (random : Bool := false) :
    ByteArray :=
  let fh := Encode.serialiseFileHeader
    { organisation := if random then .randomAccess else .sequential, extTemplates := false,
      pageCount := some pages }
  if random then pack (fh ++ (segs.map (·.1)).flatten ++ (segs.map (·.2)).flatten)
  else pack (fh ++ (segs.map fun (h, d) => h ++ d).flatten)

/-- Page information data. -/
def pageInfo (w h : Nat) (defPix : Bool := false) (striped : Bool := false)
    (maxStripe : Nat := 0) (op : CombOp := .or) (override : Bool := false) : List UInt8 :=
  Encode.serialisePageInfo
    { width := w, height := h, xRes := 0, yRes := 0,
      flags := { lossless := true, refinements := false, defaultPixel := defPix,
                 defaultOp := op, auxBuffers := false, opOverride := override },
      striped, maxStripe }

/-- The template-0 nominal AT pixels. -/
def nominalT0 : List ATPixel := [⟨3, -1⟩, ⟨-3, -1⟩, ⟨2, -2⟩, ⟨-2, -2⟩]

/-- Generic region data (header + coded data) coding the pixels `f` (`w × h`) at `(x, y)`
with operator `op`: MQ template 0, or MMR; for an unknown length the declared height is
`0xFFFFFFFF` and the row count is appended (7.2.7). -/
def genericData (w h x y : Nat) (op : CombOp) (f : Nat → Nat → Bool) (mmr : Bool)
    (unknownLen : Bool := false) : List UInt8 :=
  let sb := Spec.Bitmap.ofFn w h f
  let coded := if mmr then Encode.Mmr.encodeBytes sb false ++ (if unknownLen then [0, 0] else [])
    else Encode.Generic.encodeBytes
      { width := w, height := h, gbTemplate := 0, atPixels := nominalT0 } sb
  let hdr := Encode.serGenericRegionHeader
    { region := { width := w, height := if unknownLen then 0xFFFFFFFF else h, x, y, op },
      flags := { mmr, template := 0, tpgdon := false, ext := false },
      atPixels := if mmr then [] else nominalT0 }
  hdr ++ coded ++ (if unknownLen then be32 h else [])

/-- Pixel patterns. -/
def patA (x y : Nat) : Bool := (x * 3 + y * 5) % 7 < 3 || x == y
/-- See `patA`. -/
def patB (x y : Nat) : Bool := (x + y) % 3 == 0
/-- See `patA`. -/
def patC (x y : Nat) : Bool := x % 4 == 1 || y % 5 == 2

/-- Whether `x` failed with this kind and stage, and the predicate on the error holds. -/
def failsWith {α : Type} (x : Except Error α) (k : ErrorKind) (s : Stage)
    (p : Error → Bool := fun _ => true) : Bool :=
  match x with
  | .error e => e.kind == k && e.stage == s && p e
  | .ok _ => false

/-! ## 2. Hand-built files -/

/-- One page (40 × 20, default pixel 0): an MQ region at (3, 4) and an MMR region at
(30, 12) partly outside, both OR. -/
def onePage : IO Nat := do
  let mut f := 0
  let segs := [seg 0 .pageInfo 1 (pageInfo 40 20),
    seg 1 .immediateGeneric 1 (genericData 21 9 3 4 .or patA false),
    seg 2 .immediateLosslessGeneric 1 (genericData 16 10 30 12 .or patB true),
    seg 3 .endOfPage 1 [], seg 4 .endOfFile 0 []]
  let exp := fun x y =>
    (3 ≤ x && x < 24 && 4 ≤ y && y < 13 && patA (x - 3) (y - 4)) ||
    (30 ≤ x && 12 ≤ y && patB (x - 30) (y - 12))
  for random in [false, true] do
    match decodeFile Limits.default (mkFile segs 1 random) with
    | .ok pages =>
      f := f + (← expect s!"one page (random access {random})"
        (pages.size == 1 && pages.all fun p =>
          p.number == 1 && !p.defaultPixel && hasPixels p.bitmap 40 20 exp))
    | .error e => f := f + (← expect s!"one page (random access {random}): {errorLine e}" false)
  return f

/-- Two pages, in the sequential and the random-access organisation: page 1 default pixel 0
with an MQ region (OR); page 2 default pixel 1 with an MMR region (XOR), 17 wide (raster
padding = default pixel). -/
def twoPages : IO Nat := do
  let mut f := 0
  let segs := [seg 0 .pageInfo 1 (pageInfo 30 12),
    seg 1 .immediateGeneric 1 (genericData 21 9 2 1 .or patA false),
    seg 2 .endOfPage 1 [],
    seg 3 .pageInfo 2 (pageInfo 17 11 true (op := .xor)),
    seg 4 .immediateGeneric 2 (genericData 13 7 4 3 .xor patC true),
    seg 5 .endOfPage 2 [], seg 6 .endOfFile 0 []]
  let e1 := fun x y => 2 ≤ x && x < 23 && 1 ≤ y && y < 10 && patA (x - 2) (y - 1)
  let e2 := fun x y => !(4 ≤ x && 3 ≤ y && y < 10 && patC (x - 4) (y - 3))
  for random in [false, true] do
    match decodeFile Limits.default (mkFile segs 2 random) with
    | .ok pages =>
      let ok := match pages.toList with
        | [p1, p2] => p1.number == 1 && p2.number == 2 && !p1.defaultPixel && p2.defaultPixel &&
            hasPixels p1.bitmap 30 12 e1 && hasPixels p2.bitmap 17 11 e2
        | _ => false
      f := f + (← expect s!"two pages (random access {random})" ok)
      -- the raster padding of page 2 (17 wide) is the default pixel 1
      f := f + (← expect "two pages: rasters = pbm default pixel"
        (rasters pages == (pages.foldl (fun a p => a ++ p.bitmap.pbm p.defaultPixel) .empty)
          && (rasters pages).size == 4 * 12 + 3 * 11))
    | .error e => f := f + (← expect s!"two pages (random access {random}): {errorLine e}" false)
  return f

/-- A striped page of unknown height (maximum stripe 8): an unknown-length MQ region of 8
rows at y = 0, end of stripe 7, a known-length MMR region of 5 rows at y = 8, end of stripe
12 → a 19 × 13 page. Also: no end of stripe → malformed (page, b = 6). -/
def stripedPage : IO Nat := do
  let mut f := 0
  let pi := pageInfo 19 unknownPageHeight false true 8
  let r1 := seg 1 .immediateGeneric 1 (genericData 19 8 0 0 .or patA false true) true
  let r2 := seg 3 .immediateGeneric 1 (genericData 19 5 0 8 .or patB true)
  let segs := [seg 0 .pageInfo 1 pi, r1, seg 2 .endOfStripe 1 (be32 7), r2,
    seg 4 .endOfStripe 1 (be32 12), seg 5 .endOfPage 1 [], seg 6 .endOfFile 0 []]
  let exp := fun x y => if y < 8 then patA x y else patB x (y - 8)
  match decodeFile Limits.default (mkFile segs 1) with
  | .ok pages =>
    f := f + (← expect "striped unknown height: 19x13"
      (pages.size == 1 && pages.all fun p => hasPixels p.bitmap 19 13 exp))
  | .error e => f := f + (← expect s!"striped unknown height: {errorLine e}" false)
  let segs := [seg 0 .pageInfo 1 pi, r1, seg 5 .endOfPage 1 [], seg 6 .endOfFile 0 []]
  f := f + (← expect "striped unknown height without end of stripe → malformed b=6"
    (failsWith (decodeFile Limits.default (mkFile segs 1)) .malformed .page (·.b == 6)))
  return f

/-- Unsupported segment types and interleaved pages; ignored profiles and comments;
`maxDecodedBytes`. -/
def gapChecks : IO Nat := do
  let mut f := 0
  let pi := seg 0 .pageInfo 1 (pageInfo 16 8)
  let reg := seg 2 .immediateGeneric 1 (genericData 16 8 0 0 .or patC false)
  let tail := [seg 3 .endOfPage 1 [], seg 4 .endOfFile 0 []]
  -- a symbol dictionary (type 0): unsupported at its header start, a = 0, b = number
  let sd := seg 1 .symbolDict 1 [0, 0, 1, 2, 3]
  let file := mkFile ([pi, sd, reg] ++ tail) 1
  let sdStart := 13 + 11 + 19
  f := f + (← expect "symbol dictionary → unsupported (segment, a = 0, b = 1, header offset)"
    (failsWith (decodeFile Limits.default file) .unsupported .segment
      fun e => e.a == 0 && e.b == 1 && e.offset == sdStart))
  -- an intermediate generic region (36): unsupported until 4.7
  let ig := seg 1 .intermediateGeneric 1 (genericData 16 8 0 0 .or patC false)
  f := f + (← expect "intermediate generic region → unsupported (a = 36)"
    (failsWith (decodeFile Limits.default (mkFile ([pi, ig, reg] ++ tail) 1))
      .unsupported .segment (·.a == 36)))
  -- extensions: a comment is ignored, a necessary unknown one is unsupported
  let cmt := seg 1 .extension 1 (be32 0x20000000 ++ [65, 0, 66, 0])
  let ok := mkFile ([pi, cmt, reg] ++ tail) 1
  f := f + (← expect "comment extension and profiles ignored"
    (match decodeFile Limits.default
        (mkFile [seg 0 .profiles 0 (be32 1 ++ be32 1), seg 1 .pageInfo 1 (pageInfo 16 8),
          seg 2 .extension 1 (be32 0x20000000 ++ [65, 0, 66, 0]),
          seg 3 .immediateGeneric 1 (genericData 16 8 0 0 .or patC false),
          seg 4 .endOfPage 1 [], seg 5 .endOfFile 0 []] 1) with
     | .ok pages => pages.size == 1 && pages.all fun p => hasPixels p.bitmap 16 8 patC
     | .error _ => false))
  f := f + (← expect "comment extension: same pages as without it"
    (match decodeFile Limits.default ok, decodeFile Limits.default (mkFile ([pi, reg] ++ tail) 1)
     with
     | .ok a, .ok b => pbmFile a == pbmFile b
     | _, _ => false))
  let nec := seg 1 .extension 1 (be32 0x80001234)
  f := f + (← expect "necessary unknown extension → unsupported"
    (failsWith (decodeFile Limits.default (mkFile ([pi, nec, reg] ++ tail) 1))
      .unsupported .segment (·.a == 0x80001234)))
  -- interleaved pages: page 1, page 2, then a region of page 1
  let inter := [pi, seg 1 .pageInfo 2 (pageInfo 8 8), reg, seg 3 .endOfPage 1 [],
    seg 4 .endOfPage 2 [], seg 5 .endOfFile 0 []]
  f := f + (← expect "interleaved pages → unsupported (page, a = 1, b = 2)"
    (failsWith (decodeFile Limits.default (mkFile inter 2)) .unsupported .page
      fun e => e.a == 1 && e.b == 2))
  -- decoded bytes: two 16 x 8 pages are 32 bytes
  let two := [pi, reg, seg 3 .endOfPage 1 [], seg 5 .pageInfo 2 (pageInfo 16 8),
    seg 6 .endOfPage 2 [], seg 7 .endOfFile 0 []]
  let L : Limits := { maxDecodedBytes := 31 }
  f := f + (← expect "maxDecodedBytes: 32 bytes over a bound of 31 → limitExceeded"
    (failsWith (decodeFile L (mkFile two 2)) (.limitExceeded .decodedBytes) .page
      fun e => e.a == 32 && e.b == 31))
  f := f + (← expect "maxDecodedBytes: bound 32 accepted"
    ((decodeFile { maxDecodedBytes := 32 } (mkFile two 2)).toBool))
  -- the strict operator rule and `lenientOp`
  let piNo := seg 0 .pageInfo 1 (pageInfo 16 8 false false 0 .or false)
  let regX := seg 2 .immediateGeneric 1 (genericData 16 8 0 0 .xor patC false)
  let fx := mkFile ([piNo, regX] ++ tail) 1
  f := f + (← expect "operator not overridable → malformed (page, b = 1)"
    (failsWith (decodeFile Limits.default fx) .malformed .page (·.b == 1)))
  f := f + (← expect "lenientOp: accepted"
    ((decodeFile Limits.default fx { lenientOp := true }).toBool))
  return f

/-! ## 3. Corpus -/

/-- Segment type codes this phase decodes (generic regions, page information, end of page,
stripe and file, profiles, extension). -/
def supportedTypes : List Nat := [38, 39, 48, 49, 50, 51, 52, 62]

/-- Streams on which we and jbig2dec 0.20 knowingly disagree (3.9's findings), with the
reason, and optionally a stream of the same directory coding the same page that jbig2dec
decodes: our page must then equal jbig2dec's page of that stream. -/
def knownDeviations : List (String × String × Option String) :=
  [ ("generic_template0_ext.jbig2", "extended template: jbig2dec refuses it (no oracle)",
      some "generic_template0.jbig2"),
    ("generic_template0_ext_custom_at.jbig2", "extended template: jbig2dec refuses it",
      some "generic_template0.jbig2"),
    ("generic_template0_ext_custom_at_tpgdon.jbig2", "extended template: jbig2dec refuses it",
      some "generic_template0_custom_at_tpgdon.jbig2"),
    ("generic_unknown_length_custom_at.jbig2",
      "jbig2dec mis-measures the unknown length (FF AC inside the AT bytes, Gotchas 1.3)",
      some "generic_template0.jbig2"),
    ("lenient_colour_region.jbig2", "region flag COLEXTFLAG: unsupported (1.4); 7.4 decides",
      none),
    ("lenient_mmr_rows_missing.jbig2", "MMR data ends before the last row: truncated (3.7a); \
      jbig2dec leaves the rows white; 7.4 decides", none),
    ("lenient_reserved_region_flags.jbig2", "reserved region flag bits: malformed (1.4); \
      7.4 decides", none) ]

/-- Runs `jbig2dec -t pbm -o tmp p`: `some (exit code, output bytes, stderr)`, `none` when
it could not be run. -/
def runJbig2dec (p : System.FilePath) : IO (Option (UInt32 × ByteArray × String)) := do
  let (h, tmp) ← IO.FS.createTempFile
  h.flush
  let out ← (some <$> IO.Process.output
      { cmd := "jbig2dec", args := #["-t", "pbm", "-o", tmp.toString, p.toString] })
    <|> pure none
  let res ← match out with
    | some o => pure (some (o.exitCode, ← IO.FS.readBinFile tmp, o.stderr))
    | none => pure none
  try IO.FS.removeFile tmp catch _ => pure ()
  return res

/-- Whether `jbig2dec` is installed: `jbig2dec --version` runs and exits 0 (a missing command
may "run" with a nonzero exit code on CI runners, Gotchas 3.c1). -/
def haveJbig2dec : IO Bool := do
  let probe ← (some <$> IO.Process.output { cmd := "jbig2dec", args := #["--version"] })
    <|> pure none
  return match probe with
    | some o => o.exitCode == 0
    | none => false

/-- The corpus part over the streams whose file name satisfies `keep` (module doc). -/
def runCorpusWith (keep : String → Bool) : IO Nat := do
  let root : System.FilePath := "corpus/files"
  if !(← root.pathExists) then
    IO.println "  decode: corpus/files absent, corpus part skipped"
    return 0
  let tool ← haveJbig2dec
  let mut f := 0
  let mut nStreams := 0
  let mut nDecoded := 0
  let mut nMatch := 0
  let mut nKnown := 0
  for g in ["jbig2dec", "artifex-tests", "serenity", "hayro-jbig2"] do
    let dir := root / g
    if !(← dir.pathExists) then continue
    let files := (← dir.walkDir).qsort (fun a b => a.toString < b.toString)
    for p in files do
      if p.extension != some "jb2" && p.extension != some "jbig2" then continue
      let name := p.fileName.getD p.toString
      if !keep name then continue
      let d ← IO.FS.readBinFile p
      let .ok pf := parseFile Limits.default d | continue
      if !pf.segments.all (supportedTypes.contains ·.header.type.toCode) then continue
      nStreams := nStreams + 1
      let ours := decodeFile Limits.default d
      if ours.toBool then nDecoded := nDecoded + 1
      if !tool then
        if let .error e := ours then IO.println s!"    {name}: we fail ({errorLine e})"
        continue
      let some (code, out, err) ← runJbig2dec p
        | f := f + (← expect s!"{name}: jbig2dec could not be run" false)
      let refFails := code != 0 || out.size == 0 || (err.splitOn "FATAL").length > 1
      let mine := ours.toOption.map pbmFile
      if mine == some out && !refFails then nMatch := nMatch + 1; continue
      if mine.isNone && refFails then nMatch := nMatch + 1; continue
      let why := match ours with
        | .ok pages => if refFails then s!"we decode {pages.size} page(s), jbig2dec fails"
          else s!"pages differ ({(mine.getD .empty).size} vs {out.size} bytes)"
        | .error e => s!"we fail ({errorLine e}), jbig2dec decodes"
      match knownDeviations.find? (·.1 == name) with
      | some (_, r, none) =>
        nKnown := nKnown + 1
        IO.println s!"    known deviation {name}: {why} ({r})"
      | some (_, r, some other) =>
        match mine, ← runJbig2dec (p.withFileName other) with
        | some m, some (0, o, _) =>
          if m == o then
            nKnown := nKnown + 1
            IO.println s!"    known deviation {name}: {why} ({r}); our page = jbig2dec's {other}"
          else f := f + (← expect s!"{g}/{name}: {why}; our page ≠ jbig2dec's {other}" false)
        | _, _ => f := f + (← expect s!"{g}/{name}: {why}; no comparison with {other}" false)
      | none => f := f + (← expect s!"{g}/{name}: {why}" false)
  IO.println s!"  decode: corpus {nStreams} streams with supported types, {nDecoded} decoded, \
    {if tool then s!"{nMatch} agree with jbig2dec, {nKnown} known deviations"
     else "jbig2dec not installed, comparison skipped"}"
  return f

/-- The corpus part over every stream. -/
def runCorpus : IO Nat := runCorpusWith fun _ => true

/-! ## Suite -/

/-- Runs every check; returns the number of failures. -/
def run : IO Nat := do
  let mut f := 0
  f := f + (← sha1Checks true)
  f := f + (← onePage)
  f := f + (← twoPages)
  f := f + (← stripedPage)
  f := f + (← gapChecks)
  f := f + (← runCorpus)
  return f

end JBIG2.Tests.Decode
