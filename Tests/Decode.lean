import JBIG2.Decode
import JBIG2Encode.Generic
import JBIG2Encode.Mmr
import JBIG2Encode.Segment
import JBIG2Encode.SegmentData
import JBIG2Encode.Refine
import JBIG2Encode.File
import JBIG2Encode.Text
import Tests.Huffman

/-!
# Tests: the control procedure `JBIG2.decodeFile` (tasks 3.10, 4.7, 5.6)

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
   stripe segments (final height = last end row + 1); a symbol dictionary with a short
   header → `truncated`; unsupported types (pattern dictionary 16, a necessary unknown
   extension) → `unsupported` with
   the documented details; interleaved pages → `unsupported` stage `page`; a comment
   extension and a profiles segment are ignored; `Limits.maxDecodedBytes` is enforced.
   Task 4.7 (`refineChecks`, `storeChecks`; refinement data from the reference encoder
   `Encode.Refine.encodeBytes`): an immediate refinement of the page area under a region
   partly outside the page (outside reads 0; REPLACE exempt from the page operator rule);
   refinement of a stored intermediate generic region (42 → 36) and a chain 36 → 40 → 43;
   the 7.4.7.5 rules (page refinement not REPLACE → `malformed` refine `b = 2`, geometry
   differing from the referred region → `b = 3`; both accepted with `lenientRefine`); an
   intermediate generic region is not placed; the store (`Control.walk` on a validated
   structure): stored only with its retention bit, a referred region consumed, a code table
   (53) parsed and stored (`State.table?` = `parseCodeTable`), released by a referring
   segment's retention bit 0 and kept with 1, page results released at the end of their
   page, `Limits.maxRetainedBytes` enforced (stored bitmap + page buffer).
   Task 5.6 (`symbolCodeChecks`, `symbolTextChecks`): the symbol ID Huffman table of
   7.4.3.1.7 on hand-made bits (run codes 32 and 33, the resulting B.3 codes, the reader at
   the next byte; a run past SBNUMSYMS `b = 23`, RUNCODE32 first `b = 22`, over-subscribed
   run codes `b = 21`, no symbols); a hand-coded Huffman symbol dictionary (one height
   class, uncompressed collective bitmap, export runs) and a Huffman text region coded by
   `Encode.Text.encodeHuffman` (DT by a referred user table, `Encode.File.sampleTable`)
   decode to `Encode.Text.compose`'s region, with the references in either order and with
   standard tables; a missing user table (`b = 20`, `a` = its index), no dictionary, and
   `maxSymbolsTotal` fail as documented; an intermediate text region (4) is stored, not
   placed, and the dictionary is stored with its symbols; the bitmap coding context rules of
   7.4.2.2 (used without a retaining last dictionary `b = 21`, other parameters `b = 22`,
   Huffman without SDREFAGG `b = 23`, a retaining empty dictionary keeps 2^16 generic
   contexts and is reused).
3. **Corpus** (skipped when `corpus/files` is absent; run from the repository root): every
   `.jb2`/`.jbig2` of the `jbig2dec`, `artifex-tests`, `serenity` and `hayro-jbig2` groups
   whose segment types lie in `supportedTypes` is decoded by `decodeFile` and, when
   `jbig2dec` is installed (probed once with `--version`, Gotchas 3.c1), its pages as PBM
   files (concatenated) are compared byte for byte with `jbig2dec -t pbm -o`. Streams on
   `knownDeviations` do not fail the suite (3.9's, 4.7's and 5.6's findings); streams on
   `jbig2decLoops` are not given to jbig2dec (it does not terminate) and must be refused.
   `annexHCheck`: Annex H.1 without its pattern dictionaries and halftone regions, three
   pages, compared with jbig2dec on the same filtered file. Interpreted, the corpus part is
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
    (refs : List Nat := []) (retain : List Bool := [false, false, false, false, false]) :
    List UInt8 :=
  Encode.serialiseHeader
    { number := num, type := t, deferredNonRetain := false, pageAssocLong := false,
      longForm := false, retention := retain, referred := refs, page, dataLength := len }

/-- A segment of the sequential organisation: header then data. `retain` are the five
short-form retention bits (bit 0: this segment; bit `k`: its `k`-th referred segment). -/
def seg (num : Nat) (t : SegmentType) (page : Nat) (data : List UInt8)
    (unknownLen : Bool := false) (refs : List Nat := [])
    (retain : List Bool := [false, false, false, false, false]) : List UInt8 × List UInt8 :=
  (segHeader num t page (if unknownLen then none else some data.length) refs retain, data)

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
  -- a symbol dictionary (type 0) whose data header is cut short: truncated
  let sd := seg 1 .symbolDict 1 [0, 0, 1, 2, 3]
  f := f + (← expect "symbol dictionary with a short header → truncated"
    (failsWith (decodeFile Limits.default (mkFile ([pi, sd, reg] ++ tail) 1)) .truncated
      .segment))
  -- a pattern dictionary (16): unsupported until phase 6
  let pd := seg 1 .patternDict 1 [0, 4, 4, 0, 0, 0, 0]
  f := f + (← expect "pattern dictionary → unsupported (a = 16)"
    (failsWith (decodeFile Limits.default (mkFile ([pi, pd, reg] ++ tail) 1))
      .unsupported .segment (·.a == 16)))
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

/-! ## Task 4.7: refinement regions, intermediate regions, the store -/

/-- The nominal GRTEMPLATE 0 AT pixels. -/
def nominalR0 : List ATPixel := [⟨-1, -1⟩, ⟨-1, -1⟩]

/-- Refinement region data (header + coded data, GRTEMPLATE 0, nominal AT, TPGRON `tp`)
coding the pixels `f` (`w × h`) at `(x, y)` with operator `op` against the reference `ref`
(`refW × refH`, pixels `ref`) at DX = DY = 0. -/
def refineData (w h x y : Nat) (op : CombOp) (refW refH : Nat) (ref : Nat → Nat → Bool)
    (f : Nat → Nat → Bool) (tp : Bool := false) : List UInt8 :=
  let p : Spec.Refine.Params :=
    { width := w, height := h, grTemplate := 0, reference := Spec.Bitmap.ofFn refW refH ref,
      tpgron := tp, atPixels := nominalR0 }
  Encode.serRefineRegionHeader
    { region := { width := w, height := h, x, y, op },
      flags := { template := 0, tpgron := tp }, atPixels := nominalR0 } ++
    Encode.Refine.encodeBytes p (Spec.Bitmap.ofFn w h f)

/-- Retention bits: this segment retained (`self`) and its first referred segment
(`first`). -/
def ret (self first : Bool) : List Bool := [self, first, false, false, false]

/-- Whether `decodeFile` gives exactly one page with pixels `exp` (`w × h`). -/
def onePageIs (x : Except Error (Array Page)) (w h : Nat) (exp : Nat → Nat → Bool) : Bool :=
  match x with
  | .ok pages => pages.size == 1 && pages.all fun p => hasPixels p.bitmap w h exp
  | .error _ => false

/-- Refinement checks (module doc, task 4.7). -/
def refineChecks : IO Nat := do
  let mut f := 0
  let tail := [seg 8 .endOfPage 1 [], seg 9 .endOfFile 0 []]
  -- the page (24 × 16, default operator OR, not overridable) with patA (20 × 12) at (2, 3)
  let pi := seg 0 .pageInfo 1 (pageInfo 24 16)
  let gen := seg 1 .immediateGeneric 1 (genericData 20 12 2 3 .or patA false)
  let page := fun x y => 2 ≤ x && x < 22 && 3 ≤ y && y < 15 && patA (x - 2) (y - 3)
  -- refinement of the page area: 10 × 8 at (16, 10), partly outside (outside reads 0)
  let area := fun i j => 16 + i < 24 && 10 + j < 16 && page (16 + i) (10 + j)
  for tp in [false, true] do
    let rp := seg 2 .immediateRefine 1 (refineData 10 8 16 10 .replace 10 8 area patB tp)
    let exp := fun x y => if 16 ≤ x && 10 ≤ y then patB (x - 16) (y - 10) else page x y
    f := f + (← expect s!"refinement of the page area (REPLACE, TPGRON {tp})"
      (onePageIs (decodeFile Limits.default (mkFile ([pi, gen, rp] ++ tail) 1)) 24 16 exp))
  -- the page area is the area under the region: coding against the whole page fails
  let rpWhole := seg 2 .immediateRefine 1 (refineData 10 8 16 10 .replace 24 16 page patB)
  f := f + (← expect "refinement of the page: reference is the area, not the whole page"
    (!onePageIs (decodeFile Limits.default (mkFile ([pi, gen, rpWhole] ++ tail) 1)) 24 16
      fun x y => if 16 ≤ x && 10 ≤ y then patB (x - 16) (y - 10) else page x y))
  -- 7.4.7.5: a refinement of the page must use REPLACE
  let rpOr := seg 2 .immediateRefine 1 (refineData 10 8 16 10 .or 10 8 area patB)
  let fOr := mkFile ([pi, gen, rpOr] ++ tail) 1
  f := f + (← expect "refinement of the page with OR → malformed (refine, a = 0, b = 2)"
    (failsWith (decodeFile Limits.default fOr) .malformed .refine
      fun e => e.a == 0 && e.b == 2))
  f := f + (← expect "refinement of the page with OR: lenientRefine accepts"
    (onePageIs (decodeFile Limits.default fOr { lenientRefine := true }) 24 16
      fun x y => page x y || (16 ≤ x && 10 ≤ y && patB (x - 16) (y - 10))))
  -- refinement of an intermediate generic region: 36 (patA, 12 × 9 at (5, 4)) → 42 (patC)
  let ig := seg 1 .intermediateGeneric 1 (genericData 12 9 5 4 .or patA false) (retain := ret true false)
  let r42 := seg 2 .immediateRefine 1 (refineData 12 9 5 4 .or 12 9 patA patC) (refs := [1])
  let exp := fun x y => 5 ≤ x && x < 17 && 4 ≤ y && y < 13 && patC (x - 5) (y - 4)
  f := f + (← expect "refinement of an intermediate generic region (36 → 42)"
    (onePageIs (decodeFile Limits.default (mkFile ([pi, ig, r42] ++ tail) 1)) 24 16 exp))
  -- a chain 36 → 40 → 43 (lossless)
  let r40 := seg 2 .intermediateRefine 1 (refineData 12 9 5 4 .or 12 9 patA patC)
    (refs := [1]) (retain := ret true false)
  let r43 := seg 3 .immediateLosslessRefine 1 (refineData 12 9 5 4 .or 12 9 patC patB true)
    (refs := [2])
  let expB := fun x y => 5 ≤ x && x < 17 && 4 ≤ y && y < 13 && patB (x - 5) (y - 4)
  f := f + (← expect "refinement chain 36 → 40 → 43"
    (onePageIs (decodeFile Limits.default (mkFile ([pi, ig, r40, r43] ++ tail) 1)) 24 16 expB))
  -- an intermediate result alone is not placed
  f := f + (← expect "intermediate generic and refinement regions are not placed"
    (onePageIs (decodeFile Limits.default (mkFile ([pi, ig, r40] ++ tail) 1)) 24 16
      fun _ _ => false))
  -- 7.4.7.5: size, location and operator equal to the referred region's
  let rMoved := seg 2 .immediateRefine 1 (refineData 12 9 6 4 .or 12 9 patA patC) (refs := [1])
  let fMoved := mkFile ([pi, ig, rMoved] ++ tail) 1
  f := f + (← expect "refinement at another location than its region → malformed (a = 2, b = 3)"
    (failsWith (decodeFile Limits.default fMoved) .malformed .refine
      fun e => e.a == 2 && e.b == 3))
  f := f + (← expect "refinement at another location: lenientRefine accepts"
    ((decodeFile Limits.default fMoved { lenientRefine := true }).toBool))
  return f

/-- The control state after walking the first `upto` nodes of a validated file (no final
emit). -/
def walkFile (L : Limits) (bytes : ByteArray) (upto : Nat := 1000) (opt : DecodeOptions := {}) :
    Except Error Control.State := do
  let pf ← parseFile L bytes
  let s ← validate L pf opt.graph
  Control.walk L opt { main := bytes } (s.nodes.toList.take upto) 0 {}

/-- Store checks (module doc, task 4.7). -/
def storeChecks : IO Nat := do
  let mut f := 0
  let pi := seg 1 .pageInfo 1 (pageInfo 16 8)
  -- a code table (B.2; Tests.Huffman's first table) as a global segment
  let tbl := (Tests.Huffman.tableData true 3 3 (-5) 11 [(2, 2), (3, 1), (2, 3), (3, 1)] 4 4 3).toList
  let expT := Tests.Huffman.tableOf Limits.default (pack tbl)
  let ct := seg 0 .tables 0 tbl (retain := ret true false)
  let cmt (n : Nat) (keep : Bool) := seg n .extension 0 (be32 0x20000000 ++ [65, 0, 66, 0])
    (refs := [0]) (retain := ret false keep)
  let isTable (st : Control.State) (j : Nat) : Bool :=
    match st.table? j, expT with
    | some (t, _), some t' => t == t'
    | _, _ => false
  match walkFile Limits.default (mkFile [ct, pi, seg 2 .endOfPage 1 [], seg 3 .endOfFile 0 []] 1)
  with
  | .ok st => f := f + (← expect "code table parsed and stored (kept after the page ends)"
      (isTable st 0 && st.store.size == 1 && st.retained == 0))
  | .error e => f := f + (← expect s!"code table: {errorLine e}" false)
  match walkFile Limits.default (mkFile [ct, cmt 1 true, cmt 2 false, seg 3 .endOfFile 0 []] 0),
      walkFile Limits.default (mkFile [ct, cmt 1 true, seg 3 .endOfFile 0 []] 0) with
  | .ok st, .ok st' => f := f + (← expect "code table released by a retention bit 0, kept by 1"
      ((st.table? 0).isNone && isTable st' 0))
  | _, _ => f := f + (← expect "code table retention: decode failed" false)
  let ctNo := seg 0 .tables 0 tbl
  match walkFile Limits.default (mkFile [ctNo, seg 1 .endOfFile 0 []] 0) with
  | .ok st => f := f + (← expect "code table with retention bit 0: not stored" st.store.isEmpty)
  | .error e => f := f + (← expect s!"code table not retained: {errorLine e}" false)
  -- an intermediate generic region: stored with its retention bit, released at page end
  let ig (keep : Bool) := seg 2 .intermediateGeneric 1 (genericData 16 8 0 0 .or patC false)
    (retain := ret keep false)
  let close := [seg 5 .endOfPage 1 [], seg 6 .endOfFile 0 []]
  match walkFile Limits.default (mkFile ([pi, ig true] ++ close) 1) 2,
      walkFile Limits.default (mkFile ([pi, ig false] ++ close) 1) 2 with
  | .ok st, .ok st' =>
    f := f + (← expect "intermediate region stored iff retained (16 bytes)"
      ((match st.stored? 1 with
       | some (.region ri b) => ri.width == 16 && hasPixels b 16 8 patC && st.retained == 16
       | _ => false) && st'.store.isEmpty && st'.retained == 0))
  | _, _ => f := f + (← expect "intermediate region store: decode failed" false)
  match walkFile Limits.default (mkFile [pi, ig true, seg 3 .endOfPage 1 []] 1) with
  | .ok st => f := f + (← expect "page results released at the end of the page"
      (st.store.isEmpty && st.retained == 0 && st.pages.size == 1))
  | .error e => f := f + (← expect s!"page release: {errorLine e}" false)
  -- a referred region is consumed by its refinement
  let r42 := seg 3 .immediateRefine 1 (refineData 16 8 0 0 .or 16 8 patC patA) (refs := [2])
    (retain := ret false true)
  match walkFile Limits.default (mkFile ([pi, ig true, r42] ++ close) 1) 3 with
  | .ok st => f := f + (← expect "referred intermediate region consumed by the refinement"
      (st.store.isEmpty && st.retained == 0))
  | .error e => f := f + (← expect s!"consumed region: {errorLine e}" false)
  -- retained memory: 16 stored bytes + the 16-byte page buffer
  let file := mkFile [pi, ig true, seg 3 .endOfPage 1 [], seg 4 .endOfFile 0 []] 1
  f := f + (← expect "maxRetainedBytes 31: 32 bytes → limitExceeded (page, a = 32, b = 31)"
    (failsWith (decodeFile { maxRetainedBytes := 31 } file) (.limitExceeded .retainedBytes)
      .page fun e => e.a == 32 && e.b == 31))
  f := f + (← expect "maxRetainedBytes 32 accepted"
    ((decodeFile { maxRetainedBytes := 32 } file).toBool))
  -- hayro `memory_intermediate_regions`-like: unretained regions are not counted, unless
  -- deadRefs keeps them
  let fileNo := mkFile [pi, ig false, seg 3 .endOfPage 1 [], seg 4 .endOfFile 0 []] 1
  f := f + (← expect "unretained intermediate region: not counted"
    ((decodeFile { maxRetainedBytes := 31 } fileNo).toBool))
  f := f + (← expect "unretained intermediate region with deadRefs: stored and counted"
    (failsWith (decodeFile { maxRetainedBytes := 31 } fileNo { graph := { deadRefs := true } })
      (.limitExceeded .retainedBytes) .page))
  return f

/-! ## Task 5.6: symbol dictionary and text region segments -/

/-- Four bits of `v`, MSB first. -/
def bits4 (v : Nat) : List Bool := [v / 8 % 2 == 1, v / 4 % 2 == 1, v / 2 % 2 == 1, v % 2 == 1]

/-- The 35 RUNCODE prefix lengths of 7.4.3.1.7 step 1: `lens` gives the non-zero ones. -/
def runLengthBits (lens : List (Nat × Nat)) : List Bool :=
  ((List.range 35).map fun i => bits4 ((lens.lookup i).getD 0)).flatten

/-- The collective bitmap of the hand-built dictionary: 5 × 3, rows `11011`, `10101`,
`01110` (`0xD8, 0xA8, 0x70`). -/
def collective (x y : Nat) : Bool :=
  let row : Nat := [0xD8, 0xA8, 0x70].getD y 0
  x < 5 && row / 2 ^ (7 - x) % 2 == 1

/-- The two symbols the dictionary exports: columns 0–1 and 2–4 of `collective`. -/
def handSymbols : List Spec.Bitmap :=
  [Spec.Bitmap.ofFn 2 3 collective, Spec.Bitmap.ofFn 3 3 fun x y => collective (x + 2) y]

/-- Flags of a Huffman symbol dictionary with standard tables (B.4, B.2, B.1, B.1). -/
def huffDictFlags : SymbolDictFlags :=
  { huff := true, refAgg := false, huffDH := 0, huffDW := 0, huffBMSize := false,
    huffAggInst := false, ctxUsed := false, ctxRetained := false, template := 0,
    rTemplate := 0 }

/-- A Huffman symbol dictionary (SDHUFF = 1, SDREFAGG = 0) coded by hand: one height class
(HCDH = 3 by B.4), widths 2 and 3 (DW = 2, 1, OOB by B.2), an uncompressed collective
bitmap (BMSIZE = 0 by B.1, then the 3 rows), export runs 0 and 2 (B.1). -/
def huffDictData (fl : SymbolDictFlags := huffDictFlags) : List UInt8 :=
  let hdr := Encode.serSymbolDictHeader
    { flags := fl, atPixels := [], refAtPixels := [], numExSyms := 2, numNewSyms := 2 }
  let head := (Encode.Huffman.encodeSeq [(Spec.Huffman.codedB4, some 3),
    (Spec.Huffman.codedB2, some 2), (Spec.Huffman.codedB2, some 1),
    (Spec.Huffman.codedB2, none), (Spec.Huffman.codedB1, some 0)]).getD []
  let ex := (Encode.Huffman.encodeSeq [(Spec.Huffman.codedB1, some 0),
    (Spec.Huffman.codedB1, some 2)]).getD []
  hdr ++ Encode.Mmr.packBits head ++ [0xD8, 0xA8, 0x70] ++ Encode.Mmr.packBits ex

/-- The user table of the text region (`Encode.File.sampleTable`, for SBHUFFDT). -/
def sampleCoded : Spec.Huffman.CodedTable :=
  (Spec.Huffman.assignCodes Encode.File.sampleTable.toTable).getD []

/-- The fixed header of the hand-built Huffman text region (12 × 6 at (0, 0), OR, TOPLEFT,
two instances; SBHUFFDT = 3 when `userDT`, SBHUFFFS = 3 when `userFS`). -/
def textHeader (userDT userFS : Bool := false) : TextRegionHeader :=
  { region := { width := 12, height := 6, x := 0, y := 0, op := .or },
    flags := { huff := true, refine := false, logStrips := 0, refCorner := 1,
               transposed := false, combOp := .or, defPixel := false, dsOffset := 0,
               rTemplate := 0 },
    huffFlags := some
      { fs := (if userFS then 3 else 0), ds := 0, dt := (if userDT then 3 else 0),
        rdw := 0, rdh := 0, rdx := 0, rdy := 0, rsize := 0 },
    refAtPixels := [], numInstances := 2 }

/-- The plan of the hand-built text region: one strip (STRIPT = −1 + 2), symbol 0 then
symbol 1 (DT values ≥ 1: B.11 has no 0). -/
def textPlan : Encode.Text.Plan :=
  { dt0 := 1, strips := [{ dt := 2, insts := [{ s := 1, t := 0, id := 0 },
      { s := 2, t := 0, id := 1 }] }] }

/-- The specification's parameters of the hand-built region. -/
def textParams : Spec.Text.Params := Spec.Text.Params.ofHeader (textHeader true) handSymbols 0

/-- The hand-built Huffman text region data: header, the symbol ID table (RUNCODE1 has the
only code, `0`; two symbols of length 1), byte alignment, the region coded by
`Encode.Text.encodeHuffman` with DT by the user table. -/
def textData (userDT userFS : Bool := false) : List UInt8 :=
  let tb : Spec.Text.HuffTables :=
    { fs := Spec.Huffman.codedB6, ds := Spec.Huffman.codedB8,
      dt := if userDT then sampleCoded else Spec.Huffman.codedB11,
      rdw := Spec.Huffman.codedB14, rdh := Spec.Huffman.codedB14,
      rdx := Spec.Huffman.codedB14, rdy := Spec.Huffman.codedB14, rsize := Spec.Huffman.codedB1,
      symCodes := (Spec.Huffman.assignCodes [⟨1, 0, 0, .normal⟩, ⟨1, 0, 1, .normal⟩]).getD [] }
  Encode.serTextRegionHeader (textHeader userDT userFS) ++
    Encode.Mmr.packBits (runLengthBits [(1, 1)] ++ [false, false]) ++
    Encode.Mmr.packBits ((Encode.Text.encodeHuffman textParams tb textPlan).getD [])

/-- The hand-built file: a global code table (0), page information (1), the Huffman
dictionary (2), a text region of type `t` referring to `refs` (3), end of page and file. -/
def textFile (t : SegmentType := .immediateText) (refs : List Nat := [0, 2])
    (userDT userFS : Bool := false) (dict : List UInt8 := huffDictData) : ByteArray :=
  mkFile [seg 0 .tables 0 Encode.File.sampleTable.data (retain := ret true false),
    seg 1 .pageInfo 1 (pageInfo 12 6), seg 2 .symbolDict 1 dict (retain := ret true false),
    seg 3 t 1 (textData userDT userFS) (refs := refs) (retain := [true, true, true, false, false]),
    seg 4 .endOfPage 1 [], seg 5 .endOfFile 0 []] 1

/-- 7.4.3.1.7 on hand-made bits (module doc). -/
def symbolCodeChecks : IO Nat := do
  let mut f := 0
  -- RUNCODE2, 3, 32, 33 of length 2: codes 00, 01, 10, 11
  let runs := runLengthBits [(2, 2), (3, 2), (32, 2), (33, 2)]
  let rd (bits : List Bool) (tail : List UInt8 := [0xAB]) :=
    Reader.ofByteArray (pack (Encode.Mmr.packBits bits ++ tail)) .text
  -- RUNCODE3, RUNCODE32 + 00, RUNCODE33 + 000, RUNCODE2, RUNCODE2 → 3 3 3 3 0 0 0 2 2
  let body := [false, true, true, false, false, false, true, true, false, false, false,
    false, false, false, false]
  match TextSegment.readSymbolCodes 9 (rd (runs ++ body)) with
  | .ok (ft, r) =>
    let dec (b : UInt8) := (ft.decode (BitReader.ofByteArray (pack [b]))).toOption.map (·.1)
    f := f + (← expect "symbol ID table: 3333000 22 → codes (01 → 8, 110 → 2, 100 → 0)"
      (dec 0x40 == some (some 8) && dec 0xC0 == some (some 2) && dec 0x80 == some (some 0) &&
        dec 0x00 == some (some 7) && ft.codes.length == 6))
    f := f + (← expect "symbol ID table: reader at the next byte boundary (byte 20)"
      (r.pos == 20))
  | .error e => f := f + (← expect s!"symbol ID table: {errorLine e}" false)
  f := f + (← expect "RUNCODE33 past SBNUMSYMS → malformed (text, b = 23, a = 1)"
    (failsWith (TextSegment.readSymbolCodes 2 (rd (runs ++ [true, true, false, false, false])))
      .malformed .text fun e => e.b == 23 && e.a == 1))
  f := f + (← expect "RUNCODE32 first → malformed (text, b = 22)"
    (failsWith (TextSegment.readSymbolCodes 4 (rd (runs ++ [true, false, false, false])))
      .malformed .text (·.b == 22)))
  f := f + (← expect "no symbols: only the 35 lengths are read"
    (match TextSegment.readSymbolCodes 0 (rd runs []) with
     | .ok (ft, r) => ft.codes.isEmpty && r.pos == 18
     | .error _ => false))
  f := f + (← expect "over-subscribed run codes → malformed (text, b = 21, a = 0)"
    (failsWith (TextSegment.readSymbolCodes 1 (rd (runLengthBits [(1, 1), (2, 1), (3, 1)])))
      .malformed .text fun e => e.b == 21 && e.a == 0))
  return f

/-- Segment wiring of symbol dictionaries and text regions (module doc). -/
def symbolTextChecks : IO Nat := do
  let mut f := 0
  let expected := Encode.Text.compose textParams textPlan
  f := f + (← expect "hand-built text plan is valid" 
    (Encode.Text.Plan.valid { textParams with symCodeLen := 1 } textPlan))
  let pageIs (x : Except Error (Array Page)) : Bool :=
    match x with
    | .ok pages => pages.size == 1 && pages.all fun p => p.bitmap.toSpec == expected
    | .error _ => false
  f := f + (← expect "Huffman dictionary + Huffman text region (user DT table) decode"
    (pageIs (decodeFile Limits.default (textFile (userDT := true)))))
  f := f + (← expect "standard DT table, no table referred"
    (pageIs (decodeFile Limits.default (textFile (refs := [2])))))
  f := f + (← expect "references in another order (dictionary, then table)"
    (pageIs (decodeFile Limits.default (textFile (refs := [2, 0]) (userDT := true)))))
  f := f + (← expect "user DT selected, no table referred → malformed (text, b = 20, a = 0)"
    (failsWith (decodeFile Limits.default (textFile (refs := [2]) (userDT := true)))
      .malformed .text fun e => e.b == 20 && e.a == 0))
  f := f + (← expect "user FS and DT, one table → second table missing (b = 20, a = 1)"
    (failsWith (decodeFile Limits.default (textFile (userDT := true) (userFS := true)))
      .malformed .text fun e => e.b == 20 && e.a == 1))
  f := f + (← expect "no dictionary referred: SBNUMSYMS = 0, no symbol ID code → malformed"
    (match decodeFile Limits.default (textFile (refs := [0]) (userDT := true)) with
     | .error e => e.kind == .malformed
     | .ok _ => false))
  f := f + (← expect "maxSymbolsTotal 1: the 2-symbol dictionary → limitExceeded"
    (failsWith (decodeFile { maxSymbolsTotal := 1 } (textFile (userDT := true)))
      (.limitExceeded .symbolsTotal) .symbolDict))
  -- an intermediate text region (4): stored, not placed
  match walkFile Limits.default (textFile (t := .intermediateText) (userDT := true)) 4 with
  | .ok st =>
    f := f + (← expect "intermediate text region stored (region result), dictionary stored"
      ((match st.stored? 3 with
        | some (.region ri b) => ri.width == 12 && b.toSpec == expected
        | _ => false) &&
       (match st.stored? 2 with
        | some (.dict d) => d.symbols.toList.map Bitmap.toSpec == handSymbols &&
            d.contexts.isNone && d.bytes == 6
        | _ => false)))
  | .error e => f := f + (← expect s!"intermediate text: {errorLine e}" false)
  f := f + (← expect "intermediate text region: the page stays blank"
    (match decodeFile Limits.default (textFile (t := .intermediateText) (userDT := true)) with
     | .ok pages => pages.size == 1 && pages.all fun p => hasPixels p.bitmap 12 6 fun _ _ => false
     | .error _ => false))
  -- contexts: "used" needs a retaining last dictionary; Huffman without SDREFAGG has none
  let arithHd (used retained : Bool) (template : Nat) : List UInt8 :=
    Encode.serSymbolDictHeader
      { flags :=
          { huffDictFlags with
            huff := false, ctxUsed := used, ctxRetained := retained, template := template },
        atPixels := if template = 0 then nominalT0 else [⟨3, -1⟩], refAtPixels := [],
        numExSyms := 0, numNewSyms := 0 }
  let sd (d : List UInt8) (refs : List Referred) :=
    decodeSymbolSegment Limits.default (Reader.ofByteArray (pack (d ++ [0, 0, 0, 0]))) refs
  f := f + (← expect "context used, no dictionary referred → malformed (symbolDict, b = 21)"
    (failsWith (sd (arithHd true false 0) []) .malformed .symbolDict (·.b == 21)))
  f := f + (← expect "context used, last dictionary retained none → b = 21, a = 1"
    (failsWith (sd (arithHd true false 0) [.dict ⟨#[], none⟩]) .malformed .symbolDict
      fun e => e.b == 21 && e.a == 1))
  f := f + (← expect "Huffman, SDREFAGG = 0, context retained → malformed (b = 23)"
    (failsWith (sd (huffDictData { huffDictFlags with ctxRetained := true }) [])
      .malformed .symbolDict (·.b == 23)))
  match sd (arithHd false true 0) [] with
  | .error e => f := f + (← expect s!"empty arithmetic dictionary retaining: {errorLine e}" false)
  | .ok d0 =>
    f := f + (← expect "empty dictionary retains 65536 generic contexts, no refinement ones"
      (match d0.contexts with
       | some c => c.gb.size == 65536 && c.gr.size == 0 && d0.symbols.isEmpty
       | none => false))
    f := f + (← expect "context used from a retaining dictionary of the same parameters"
      ((sd (arithHd true false 0) [.dict d0]).toBool))
    f := f + (← expect "context used, another SDTEMPLATE → malformed (b = 22)"
      (failsWith (sd (arithHd true false 1) [.dict d0]) .malformed .symbolDict (·.b == 22)))
    f := f + (← expect "context used: the last referred dictionary counts"
      (failsWith (sd (arithHd true false 0) [.dict d0, .dict ⟨#[], none⟩]) .malformed
        .symbolDict (·.b == 21)))
  f := f + (← expect "Huffman dictionary, user DH selected, no table → malformed (b = 20)"
    (failsWith (sd (huffDictData { huffDictFlags with huffDH := 3 }) []) .malformed
      .symbolDict (·.b == 20)))
  return f

/-! ## 3. Corpus -/

/-- Segment type codes decoded so far (generic regions, intermediate included; refinement
regions; page information, end of page, stripe and file, profiles, code tables, extension;
task 4.7). -/
def supportedTypes : List Nat := [0, 4, 6, 7, 36, 38, 39, 40, 42, 43, 48, 49, 50, 51, 52, 53, 62]

/-- jbig2dec 0.20 stops at an intermediate generic region (type 36, NYI). -/
def nyi36 : String := "jbig2dec 0.20 does not implement the intermediate generic region (36)"

/-- jbig2dec refines a page against the whole page (7.4.7.4). -/
def pageRef : String :=
  "jbig2dec refines against the whole page, DX = DY = 0, not the page area under the region"

/-- The refinement streams of 4.7 whose image is that of another stream jbig2dec decodes. -/
def refineDeviations : List (String × String × Option String) :=
  [ ("composite_and_xnor_refine.jbig2", nyi36, some "composite_and_xnor.jbig2"),
    ("composite_or_xor_replace_refine.jbig2", nyi36, some "composite_or_xor_replace.jbig2"),
    ("memory_intermediate_regions.jbig2", nyi36 ++ "; regions never placed (blank page)",
      none),
    ("lenient_intermediate_page_refinement.jbig2",
      "hayro lenient: type 40 without reference breaks 7.3.1 (refCount); 7.4 decides", none),
    ("lenient_refinement_of_immediate_region.jbig2",
      "hayro lenient: refinement of an immediate region breaks 7.3.1 (refType); 7.4 decides",
      none),
    ("refine_page_part.jbig2", pageRef, some "generic_template0.jbig2"),
    ("bitmap-refine-page-subrect.jbig2", pageRef, some "bitmap.jbig2"),
    ("bitmap-composite-and-xnor-refine.jbig2", nyi36, some "bitmap-composite-and-xnor.jbig2"),
    ("bitmap-composite-or-xor-replace-refine.jbig2", nyi36,
      some "bitmap-composite-or-xor-replace.jbig2") ] ++
  ([ "refine_lossless", "refine_refined_region", "refine_template0",
     "refine_template0_custom_at", "refine_template0_custom_at_tpgron",
     "refine_template0_tpgron", "refine_template1", "refine_template1_tpgron",
     "refine_trailing_7fff_stripped_many" ].map fun n =>
    (n ++ ".jbig2", nyi36, some "generic_template0.jbig2")) ++
  ([ "bitmap-refine-customat-tpgron", "bitmap-refine-customat", "bitmap-refine-lossless",
     "bitmap-refine-refine", "bitmap-refine-template1-tpgron", "bitmap-refine-template1",
     "bitmap-refine-tpgron", "bitmap-refine", "bitmap-trailing-7fff-stripped-harder-refine"
   ].map fun n => (n ++ ".jbig2", nyi36, some "bitmap.jbig2"))

/-- The symbol dictionary and text region streams of 5.6 on which we and jbig2dec 0.20
disagree (the reasons of `scripts/diff-pages.py`, abridged). Every hayro stream here codes
its reference image `honeycomb`, which jbig2dec decodes from `symbol.jbig2`; every SerenityOS
`bitmap-symbol-*` stream codes the image of `bitmap.jbig2`. -/
def symbolDeviations : List (String × String × Option String) :=
  let ctx := "jbig2dec does not implement bitmap coding context used/retained (NYI)"
  let longRefs := "jbig2dec decodes nothing for a segment with more than 4 references"
  let build := "jbig2dec's Huffman table builder fails ('ran off the end of the entries table')"
  let huffRef := "jbig2dec decodes a Huffman-coded refinement with the segment's arithmetic \
    state, not a fresh decoder on the BMSIZE bytes (5.1/5.2 choice)"
  let short := "jbig2dec rejects a code table ending exactly at the end of its data"
  let lenId := "hayro lenient: symbol ID >= SBNUMSYMS, malformed here; 7.4 decides"
  let lenOob := "hayro lenient: strip without its final OOB, refused here (5.1); 7.4 decides"
  let hay (r : String) (ns : List String) := ns.map fun n => (n ++ ".jbig2", r, some "symbol.jbig2")
  let ser (r : String) (ns : List String) := ns.map fun n => (n ++ ".jbig2", r, some "bitmap.jbig2")
  hay ctx ["symbol_context_reuse", "symbol_context_reuse_refine",
    "symbol_huffman_context_reuse_refine", "symbol_huffman_context_reuse_refine_table",
    "symbol_huffman_refine_after_arithmetic"] ++
  ser ctx ["bitmap-symbol-context-reuse", "bitmap-symbol-context-reuse-refagg",
    "bitmap-symbol-context-reuse-huffman-refagg"] ++
  hay longRefs ["symbol_many_dictionaries", "huffman_text_refine_custom_sizes_offsets"] ++
  ser longRefs ["bitmap-symbol-manyrefs", "bitmap-symbol-texthuffrefinecustom",
    "bitmap-symbol-texthuffrefinecustomposdims"] ++
  hay build ["huffman_custom_aggregate_count", "huffman_custom_table_long_prefixes",
    "huffman_many_symbols", "symbol_huffman_aggregate", "symbol_huffman_aggregate_then_refine"] ++
  ser build ["bitmap-symbol-symhuffrefine-textrefine",
    "bitmap-symbol-symhuffrefine-textrefine-export", "bitmap-symbol-symhuffrefineseveral"] ++
  hay short ["huffman_custom_tables", "huffman_text_refine_custom",
    "huffman_text_refine_custom_data_size"] ++
  hay huffRef ["symbol_huffman_refine_one", "symbol_huffman_refine_offsets",
    "huffman_text_refine", "huffman_text_refine_b15", "huffman_text_refine_custom_offsets",
    "huffman_text_refine_custom_sizes", "huffman_text_refine_custom_x_offset",
    "huffman_text_refine_different_offset_tables", "huffman_text_refine_global_tables",
    "huffman_text_refine_large_offsets", "symbol_huffman_refine_text_refine",
    "symbol_huffman_refine_text_refine_export"] ++
  ser huffRef ["bitmap-symbol-symhuffrefineone", "bitmap-symbol-texthuffrefine",
    "bitmap-symbol-texthuffrefineB15", "bitmap-symbol-texthuffrefinecustomdims",
    "bitmap-symbol-texthuffrefinecustompos-global", "bitmap-symbol-texthuffrefinecustompos",
    "bitmap-symbol-texthuffrefinecustomsize"] ++
  hay "jbig2dec renders an instance placed far to the left differently from hayro's reference"
    ["text_instance_far_left"] ++
  [ ("bitmap-symbol-symhuff-texthuff-manysyms.jbig2", "Limits: collective bitmap 2359296 \
      wide > maxPageSide (5.4 checkCollective); with maxPageSide 2^22 = jbig2dec's page", none),
    ("lenient_failing_region.jbig2", lenId, none),
    ("lenient_symbol_out_of_range.jbig2", lenId, none),
    ("lenient_missing_final_oob.jbig2", lenOob, none),
    ("lenient_missing_final_oob_huffman.jbig2", lenOob, none),
    ("lenient_missing_reference.jbig2", "hayro lenient: missing referred segment \
      (segmentGraph); 7.4 decides", none),
    ("malformed_symbol_dictionary_garbage_data.jbig2", "hayro malformed: refused here as by \
      hayro; jbig2dec decodes something", none),
    ("malformed_huffman_value_out_of_range.jbig2", "hayro malformed: Huffman values are \
      unbounded Int here; hayro refuses > 32 bits, jbig2dec the table", none) ]

/-- Streams on which jbig2dec 0.20 does not terminate: not given to it; we must refuse them
(hayro's malformed set). -/
def jbig2decLoops : List String := ["malformed_symbol_dictionary_empty_height_classes.jbig2"]

/-- Streams on which we and jbig2dec 0.20 knowingly disagree (3.9's and 4.7's findings), with the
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
      7.4 decides", none) ] ++ refineDeviations ++ symbolDeviations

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
      if jbig2decLoops.contains name then
        f := f + (← expect s!"{name}: refused (jbig2dec not run: it does not terminate)"
          (!ours.toBool))
        continue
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

/-- A sequential file with the segments of `bytes` whose type code is not in `drop` (the
same headers and data). -/
def dropTypes (bytes : ByteArray) (drop : List Nat) : Option ByteArray :=
  match parseFile Limits.default bytes with
  | .ok pf =>
    pf.header.map fun fh =>
      let segs := pf.segments.toList.filter fun s => !drop.contains s.header.type.toCode
      pack (Encode.serialiseFileHeader { fh with organisation := .sequential } ++
        (segs.map fun s => Encode.serialiseHeader s.header ++
          (bytes.extract s.dataStart (s.dataStart + s.dataLen)).toList).flatten)
  | .error _ => none

/-- Annex H.1 (`annex-h.jbig2`): its pages 1 and 2 hold halftone regions (phase 6), so the
file is compared without its pattern dictionaries and halftone regions (types 16, 23):
symbol dictionaries (global and per page), text regions and generic regions on three pages,
against jbig2dec on the same filtered file. -/
def annexHCheck : IO Nat := do
  let p : System.FilePath := "corpus/files/jbig2dec/annex-h.jbig2"
  if !(← p.pathExists) then return 0
  let some d := dropTypes (← IO.FS.readBinFile p) [16, 23]
    | expect "annex-h: filtered file" false
  let ours := decodeFile Limits.default d
  let mut f ← expect "annex-h without halftones: three pages" (match ours with
    | .ok pages => pages.size == 3
    | .error _ => false)
  if !(← haveJbig2dec) then return f
  let (h, tmp) ← IO.FS.createTempFile
  h.write d
  h.flush
  let ref ← runJbig2dec tmp
  try IO.FS.removeFile tmp catch _ => pure ()
  f := f + (← expect "annex-h without halftones: pages = jbig2dec's"
    (match ours, ref with
     | .ok pages, some (0, out, _) => pbmFile pages == out
     | _, _ => false))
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
  f := f + (← refineChecks)
  f := f + (← storeChecks)
  f := f + (← symbolCodeChecks)
  f := f + (← symbolTextChecks)
  f := f + (← runCorpus)
  f := f + (← annexHCheck)
  return f

end JBIG2.Tests.Decode
