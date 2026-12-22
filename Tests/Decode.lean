import JBIG2.Decode
import JBIG2Spec.Decode
import JBIG2Encode.SymbolDict
import JBIG2Encode.Generic
import JBIG2Encode.Mmr
import JBIG2Encode.Segment
import JBIG2Encode.SegmentData
import JBIG2Encode.Refine
import JBIG2Encode.File
import JBIG2Encode.Text
import JBIG2Encode.Halftone
import Tests.Huffman

/-!
# Tests: the control procedure `JBIG2.decodeFile` (tasks 3.10, 4.7, 5.6, 6.5)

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
   header → `truncated`; unsupported types (colour palette 54, a necessary unknown
   extension) → `unsupported` with
   the documented details; interleaved pages decode (task 7.2; more in `Tests/Control.lean`); a comment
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
   Task 8.6live3 (`retainedChecks`): both decoders and presets at the retained limit
   and one byte below, including interleaving, growth and release of a global dictionary.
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
   Task 6.5 (`halftoneChecks`; data from `Encode.Halftone.patternDictData`/`halftoneData`,
   expected regions = `Spec.Halftone.renderRows` of `Encode.Halftone.gridValues`): immediate
   halftone regions (22, 23) on a rotated grid, arithmetic and MMR, with and without skip,
   both HDEFPIXEL values and several HCOMBOPs, placed with the region's operator; a global
   pattern dictionary used by two pages; an intermediate halftone region (20) stored, not
   placed, and refined (20 → 42); a grey value > GRAYMAX → `malformed` (halftone, `b = 3`);
   the dictionary stored with its patterns and counted in `maxRetainedBytes`; a halftone
   region whose dictionary is not stored → `malformed` (segment).
3. **Corpus** (skipped when `corpus/files` is absent; run from the repository root): every
   `.jb2`/`.jbig2` of the `jbig2dec`, `artifex-tests`, `serenity` and `hayro-jbig2` groups
   whose segment types lie in `supportedTypes` is decoded by `decodeFile` and, when
   `jbig2dec` is installed (probed once with `--version`, Gotchas 3.c1), its pages as PBM
   files (concatenated) are compared byte for byte with `jbig2dec -t pbm -o`. Streams on
   `knownDeviations` do not fail the suite (3.9's, 4.7's, 5.6's and 6.5's findings); streams
   on `jbig2decLoops` are not given to jbig2dec (it does not terminate) and must be refused;
   streams on `deadRefsStreams` (T.89 striped halftones that break 7.2.4) must fail the strict
   decoder and decode with `deadRefs := true` to jbig2dec's pages. `annexHCheck`: the whole
   Annex H.1 file (symbol dictionaries, text, generic and halftone regions), three pages,
   jbig2dec's document hash and, when installed, jbig2dec's pages. Interpreted, the corpus part is
   slow (minutes: the 1728×2339 `042_*` pages); use `runCorpusWith` with a name filter for
   interpreted checks. Compiled, the whole walk takes ~3 min, almost all of it in
   `slowStreams` (task 6.8), so by default only `defaultSample` is walked (a few seconds):
   every stream of `agreeSample`, the first stream of each distinct `knownDeviations` reason,
   the first of `deadRefsStreams` and every `jbig2decLoops` stream, none of `slowStreams`.
   `JBIG2_CORPUS=1` walks every stream (CI sets it).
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
  -- a colour palette (54, T.88 08/2018 clause 6.8): unsupported (out of scope)
  let cp := seg 1 .colourPalette 1 [0, 0, 0, 0]
  f := f + (← expect "colour palette → unsupported (a = 54)"
    (failsWith (decodeFile Limits.default (mkFile ([pi, cp, reg] ++ tail) 1))
      .unsupported .segment (·.a == 54)))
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
  f := f + (← expect "interleaved pages decode (task 7.2): region on page 1, page 2 blank"
    (match decodeFile Limits.default (mkFile inter 2) with
     | .ok #[p1, p2] => p1.number == 1 && hasPixels p1.bitmap 16 8 patC &&
         p2.number == 2 && hasPixels p2.bitmap 8 8 fun _ _ => false
     | _ => false))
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

/-! ## Retained results and open page buffers (8.6live3) -/

private abbrev PageImages := Except Error (List Spec.Bitmap)

/-- Verify each decoder against independent pixels or the complete expected error.
At the exact cap all pages must decode. One byte below, fail at the segment that
first needs the full charge. The decoded-byte cap still allows the whole output. -/
private def retainedBoundary (name : String) (need off : Nat) (images : List Spec.Bitmap)
    (decode : Limits → PageImages × PageImages) : IO Nat := do
  let mut failures := 0
  for cap in [need, need - 1] do
    let limits := { Limits.default with
      maxRetainedBytes := cap,
      maxDecodedBytes := (images.map Spec.Bitmap.bytes).sum }
    let (fast, spec) := decode limits
    for (path, got) in [("fast", fast), ("spec", spec)] do
      let ok := match got with
        | .ok pages => cap == need && pages == images
        | .error e => cap < need && e == Error.limitExceeded .retainedBytes .page off need cap
      failures := failures + (← expect s!"retained {name} {path} limit {cap}" ok)
  return failures

private def retainedFile (opt : DecodeOptions) (name : String) (need off : Nat)
    (images : List Spec.Bitmap) (segments : List (List UInt8 × List UInt8)) : IO Nat :=
  let data := mkFile segments images.length
  retainedBoundary name need off images fun L =>
    ((decodeFile L data opt).map fun pages => pages.toList.map (·.bitmap.toSpec),
     (Spec.decodeFile L data opt).map fun pages => pages.toList.map (·.bitmap))

/-- Short sequential headers occupy 11 bytes plus one per reference, file header
13 and page information data 19. Derive offsets from those sizes without parsing. -/
private def retainedChecks : IO Nat := do
  let mut f := 0
  let tiny := seg 0 .pageInfo 1 (pageInfo 1 1)
  let unknown := seg 0 .pageInfo 1 (pageInfo 9 unknownPageHeight false true 3)
  let stripe := seg 2 .endOfStripe 1 (be32 2)
  let tail := [seg 3 .endOfPage 1 [], seg 4 .endOfFile 0 []]
  let region := seg 1 .immediateLosslessGeneric 1 (genericData 9 2 0 1 .or patA false)
  let painted := Spec.Bitmap.ofFn 9 3 fun x y => y != 0 && patA x (y - 1)
  let pair := [Spec.Bitmap.new 1 1 false, Spec.Bitmap.new 17 2 true]
  let finish := [seg 3 .endOfPage 2 [], seg 4 .endOfFile 0 []]
  -- The two exported symbols cost three packed bytes each. The text region
  -- grows a zero-row page to twelve bytes in the same step that uses them.
  let dict := seg 0 .symbolDict 0 huffDictData (retain := ret true false)
  let info := seg 1 .pageInfo 1 (pageInfo 12 unknownPageHeight false true 6)
  let text (keep : Bool) := seg 2 .immediateLosslessText 1 textData
    (refs := [0]) (retain := ret false keep)
  let last := seg 3 .endOfStripe 1 (be32 5)
  let expected := [Encode.Text.compose textParams textPlan]
  let globals := pack (dict.1 ++ dict.2)
  for (mode, opt) in [("strict", DecodeOptions.strict), ("lenient", DecodeOptions.lenient)] do
    let file := retainedFile opt
    f := f + (← file s!"{mode} one pixel" 1 24 [.new 1 1 false] (tiny :: tail))
    f := f + (← file s!"{mode} stripe growth" 6 69 [.new 9 3 false]
      (unknown :: seg 1 .endOfStripe 1 (be32 0) :: stripe :: tail))
    f := f + (← file s!"{mode} region growth" 6 54 [painted] (unknown :: region :: stripe :: tail))
    f := f + (← file s!"{mode} concurrent pages" 7 54 pair
      (tiny :: seg 1 .pageInfo 2 (pageInfo 17 2 true) :: seg 2 .endOfPage 1 [] :: finish))
    f := f + (← file s!"{mode} closed page" 6 65 pair
      (tiny :: seg 1 .endOfPage 1 [] :: seg 2 .pageInfo 2 (pageInfo 17 2 true) :: finish))
    f := f + (← file s!"{mode} dictionary before page" 7 (35 + dict.2.length) [.new 1 1 false]
      (dict :: seg 1 .pageInfo 1 (pageInfo 1 1) :: tail))
    for keep in [false, true] do
      let need := if keep || opt.graph.deadRefs then 18 else 12
      let label := s!"{mode} text retain={keep}"
      f := f + (← file label need (66 + dict.2.length) expected
        [dict, info, text keep, last, seg 4 .endOfPage 1 [], seg 5 .endOfFile 0 []])
      -- Put the dictionary in PDF globals. The text offset is in the image stream.
      let body := pack ([info, text keep, last].flatMap fun (h,d) => h ++ d)
      f := f + (← retainedBoundary s!"embedded {label}" need 42 expected fun L =>
        ((decodeEmbedded L (some globals) body opt).map fun p => [p.bitmap.toSpec],
         (Spec.decodeEmbedded L (some globals) body opt).map fun p => [p.bitmap]))
  return f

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

-- With no symbols, 6.5.10 still reads one zero. Both public presets
-- must reject a missing code or a nonzero run with the original offset.
private def zeroTotalChecks : IO Nat := do
  let mut f := 0
  let page := seg 0 .pageInfo 1 (pageInfo 1 1)
  let plan : Encode.SymbolDict.Plan := ⟨[], []⟩
  let tb : Spec.SymbolDict.HuffTables :=
    ⟨Spec.Huffman.codedB4, Spec.Huffman.codedB2, Spec.Huffman.codedB1, Spec.Huffman.codedB1⟩
  for huff in [false, true] do
    let hdr : SymbolDictHeader :=
      { flags := { huffDictFlags with huff }, atPixels := if huff then [] else nominalT0,
        refAtPixels := [], numExSyms := 0, numNewSyms := 0 }
    let p := Spec.SymbolDict.Params.ofHeader hdr []
    let coded := if huff then Encode.SymbolDict.encodeHuffmanBytes p tb plan
      else some (Encode.SymbolDict.encodeArithBytes p plan)
    let zero : List UInt8 := if huff then [0] else [0x9F, 0xFF, 0xAC]
    f := f + (← expect s!"zero-total writer, huff={huff}" (coded == some zero))
    if huff then
      -- Five B.1 bits consumed, three sentinel bits left.
      let out := Spec.SymbolDict.decodeHuffman p tb (bitsOfList [7]) []
      f := f + (← expect "zero-total B.1 consumes one run"
        (out.map (·.2.1) == some [true, true, true]))
    let data (body : List UInt8) :=
      let dict := seg 1 .symbolDict 1 (Encode.serSymbolDictHeader hdr ++ body)
      pack (page.1 ++ page.2 ++ dict.1 ++ dict.2)
    for opt in [DecodeOptions.strict, .lenient] do
      let check (body : List UInt8) (expected : Option Error) :=
        match decodeEmbedded Limits.default none (data body) opt,
            Spec.decodeEmbedded Limits.default none (data body) opt, expected with
        | .ok a, .ok b, none =>
          a.bitmap.toSpec == Spec.Bitmap.new 1 1 false && b.bitmap == a.bitmap.toSpec
        | .error a, .error b, some e => a == e && b == e
        | _, _, _ => false
      let mode := s!"huff={huff} firstPage={opt.firstPage}"
      f := f + (← expect s!"zero-total coded zero {mode}" (check zero none))
      f := f + (← expect s!"zero-total missing run {mode}" (check [] (some
        (if huff then Error.truncated .symbolDict 51 1 0 else Error.malformed .symbolDict 59 0 9))))
      f := f + (← expect s!"zero-total oversized run {mode}"
        (if huff then check [8] (some (Error.malformed .symbolDict 51 0 9))
         else check [0, 0, 0, 0] (some (Error.malformed .symbolDict 63 0 9))))
  return f

/-- Segment wiring of symbol dictionaries and text regions (module doc). -/
def symbolTextChecks : IO Nat := do
  let mut f ← zeroTotalChecks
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
  -- The original four zero bytes decode to an oversized IAEX value.
  let bad := pack (arithHd false true 0 ++ [0, 0, 0, 0])
  f := f + (← expect "retaining dictionary rejects oversized IAEX"
    (failsWith (decodeSymbolSegment Limits.default (Reader.ofByteArray bad) [])
      .malformed .symbolDict (fun e => e.a == 0 && e.b == 9)))
  let sd (d : List UInt8) (refs : List Referred) :=
    decodeSymbolSegment Limits.default (Reader.ofByteArray (pack (d ++ [0x9F, 0xFF, 0xAC]))) refs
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

/-! ## Task 6.5: pattern dictionary and halftone region segments -/

/-- `n` patterns of `w × h` (each its own pixel pattern). -/
def htPatterns (n w h : Nat) : List Spec.Bitmap :=
  (List.range n).map fun g =>
    Spec.Bitmap.ofFn w h fun x y => (x * (g + 1) + y * (g + 2) + g) % 3 == 0

/-- A `gw × gh` grid of values below `n`. -/
def htValues (gw gh n : Nat) : List (List Nat) :=
  (List.range gh).map fun y => (List.range gw).map fun x => (x * 7 + y * 3 + x * y) % n

/-- A pattern dictionary header: `n` patterns of `w × h`, template 0. -/
def pdHeader (mmr : Bool) (w h n : Nat) : PatternDictHeader :=
  { mmr, template := 0, width := w, height := h, grayMax := n - 1 }

/-- A halftone region header: `30 × 20` at `(5, 7)` with operator `op`, a rotated 9 × 7 grid
(HGX = −300, HGY = 200, HRX = 900, HRY = 300, 8.8 fixed point). -/
def htHeader (op : CombOp) (mmr skip dp : Bool) (hop : CombOp) : HalftoneHeader :=
  { region := { width := 30, height := 20, x := 5, y := 7, op },
    flags := { mmr, template := 0, enableSkip := skip, combOp := hop, defPixel := dp },
    gridWidth := 9, gridHeight := 7, gridX := -300, gridY := 200, vecX := 900, vecY := 300 }

/-- HTREG as the specification renders the grid `vals` (`Spec.Halftone.renderRows` of
`Encode.Halftone.gridValues`, independent of any decoder). -/
def htRegion (ht : HalftoneHeader) (pd : PatternDictHeader) (vals : List (List Nat)) :
    Spec.Bitmap :=
  let p := Spec.Halftone.Params.ofHeader ht pd
  let pats := htPatterns (pd.grayMax + 1) pd.width pd.height
  (Spec.Halftone.renderRows p pats 0 (Encode.Halftone.gridValues p pats.length vals)
    (Spec.Bitmap.new p.width p.height p.defPixel)).getD (Spec.Bitmap.new 0 0 false)

/-- Pattern dictionary segment data for `pd` (patterns `htPatterns`). -/
def pdData (pd : PatternDictHeader) : List UInt8 :=
  Encode.Halftone.patternDictData pd (htPatterns (pd.grayMax + 1) pd.width pd.height)

/-- Halftone region segment data for `ht` against `pd`, grid values `vals`. -/
def htData (ht : HalftoneHeader) (pd : PatternDictHeader) (vals : List (List Nat)) :
    List UInt8 :=
  Encode.Halftone.halftoneData ht pd (htPatterns (pd.grayMax + 1) pd.width pd.height) vals

/-- The 40 × 30 page (default pixel 0) with the region `reg` at (5, 7) on it (OR on white
= the region's pixels). -/
def htPage (reg : Spec.Bitmap) (x y : Nat) : Bool :=
  5 ≤ x && x < 35 && 7 ≤ y && y < 27 && reg.get (x - 5) (y - 7)

/-- Halftone checks (module doc, task 6.5). -/
def halftoneChecks : IO Nat := do
  let mut f := 0
  let pi := seg 0 .pageInfo 1 (pageInfo 40 30)
  let tail := [seg 8 .endOfPage 1 [], seg 9 .endOfFile 0 []]
  let vals := htValues 9 7 4
  -- immediate regions: arithmetic / MMR, skip, HDEFPIXEL, HCOMBOP, types 22 and 23
  let cases : List (Bool × Bool × Bool × CombOp × SegmentType) :=
    [(false, false, false, .or, .immediateHalftone),
     (false, true, true, .and, .immediateLosslessHalftone),
     (true, false, true, .xnor, .immediateHalftone),
     (true, false, false, .replace, .immediateLosslessHalftone),
     (false, true, false, .xor, .immediateHalftone)]
  for (mmr, skip, dp, hop, t) in cases do
    let pd := pdHeader mmr 4 3 4
    let ht := htHeader .or mmr skip dp hop
    let reg := htRegion ht pd vals
    let file := mkFile ([pi, seg 1 .patternDict 1 (pdData pd) (retain := ret true false),
      seg 2 t 1 (htData ht pd vals) (refs := [1])] ++ tail) 1
    f := f + (← expect s!"halftone region (type {t.toCode}, MMR {mmr}, skip {skip}, \
        HDEFPIXEL {dp}, HCOMBOP {hop.toNat})"
      (reg.width == 30 && onePageIs (decodeFile Limits.default file) 40 30 (htPage reg)))
  -- the region's operator places HTREG: XOR over a generic region of patC
  let pd := pdHeader false 4 3 4
  let ht := htHeader .xor false false false .or
  let reg := htRegion ht pd vals
  let piX := seg 0 .pageInfo 1 (pageInfo 40 30 false false 0 .or true)
  let fileX := mkFile ([piX, seg 1 .patternDict 1 (pdData pd) (retain := ret true false),
    seg 2 .immediateGeneric 1 (genericData 40 30 0 0 .or patC false),
    seg 3 .immediateLosslessHalftone 1 (htData ht pd vals) (refs := [1])] ++ tail) 1
  f := f + (← expect "halftone region placed with its operator (XOR over a generic region)"
    (onePageIs (decodeFile Limits.default fileX) 40 30 fun x y => patC x y != htPage reg x y))
  -- a global pattern dictionary used by two pages (MMR dictionary)
  let pdG := pdHeader true 5 2 3
  let htG := htHeader .or false false false .or
  let valsG := htValues 9 7 3
  let regG := htRegion htG pdG valsG
  let two := mkFile [seg 0 .patternDict 0 (pdData pdG) (retain := ret true false),
    seg 1 .pageInfo 1 (pageInfo 40 30),
    seg 2 .immediateLosslessHalftone 1 (htData htG pdG valsG) (refs := [0])
      (retain := ret false true),
    seg 3 .endOfPage 1 [], seg 4 .pageInfo 2 (pageInfo 40 30),
    seg 5 .immediateLosslessHalftone 2 (htData htG pdG valsG) (refs := [0]),
    seg 6 .endOfPage 2 [], seg 7 .endOfFile 0 []] 2
  f := f + (← expect "global pattern dictionary used by two pages"
    (match decodeFile Limits.default two with
     | .ok pages => pages.size == 2 && pages.all fun p => hasPixels p.bitmap 40 30 (htPage regG)
     | .error _ => false))
  -- an intermediate halftone region (20): stored, not placed; refined by 42
  let pdS := seg 1 .patternDict 1 (pdData pd) (retain := ret true false)
  let ht20 := htHeader .or false true false .or
  let reg20 := htRegion ht20 pd vals
  let h20 := seg 2 .intermediateHalftone 1 (htData ht20 pd vals) (refs := [1])
    (retain := ret true false)
  f := f + (← expect "intermediate halftone region (20) not placed"
    (onePageIs (decodeFile Limits.default (mkFile ([pi, pdS, h20] ++ tail) 1)) 40 30
      fun _ _ => false))
  let r42 := seg 3 .immediateRefine 1
    (refineData 30 20 5 7 .or 30 20 (fun x y => reg20.get x y) patB) (refs := [2])
  f := f + (← expect "intermediate halftone region refined (20 → 42)"
    (onePageIs (decodeFile Limits.default (mkFile ([pi, pdS, h20, r42] ++ tail) 1)) 40 30
      fun x y => 5 ≤ x && x < 35 && 7 ≤ y && y < 27 && patB (x - 5) (y - 7)))
  -- a grey value above GRAYMAX (3 patterns, HBPP = 2, the value 3 coded)
  let pd3 := pdHeader false 4 3 3
  let ht3 := htHeader .or false false false .or
  let bad := mkFile ([pi, seg 1 .patternDict 1 (pdData pd3) (retain := ret true false),
    seg 2 .immediateHalftone 1 (Encode.Halftone.halftoneData ht3 pd3
      (htPatterns 3 4 3) (htValues 9 7 4)) (refs := [1])] ++ tail) 1
  f := f + (← expect "grey value > GRAYMAX → malformed (halftone, a = 3, b = 3)"
    (failsWith (decodeFile Limits.default bad) .malformed .halftone
      fun e => e.a == 3 && e.b == 3))
  -- the dictionary in the store: 4 patterns of 4 × 3 = 12 packed bytes
  let glob := mkFile [seg 0 .patternDict 0 (pdData pd) (retain := ret true false),
    seg 1 .endOfFile 0 []] 0
  match walkFile Limits.default glob with
  | .ok st => f := f + (← expect "pattern dictionary stored with its patterns (12 bytes)"
      ((match st.stored? 0 with
        | some (.patterns d) => d.header == pd && d.patterns.size == 4 &&
            (d.patterns.toList.zip (htPatterns 4 4 3)).all fun (b, s) => b.toSpec == s
        | _ => false) && st.retained == 12))
  | .error e => f := f + (← expect s!"pattern dictionary store: {errorLine e}" false)
  f := f + (← expect "maxRetainedBytes 11: a 12-byte dictionary → limitExceeded (a = 12)"
    (failsWith (decodeFile { maxRetainedBytes := 11 } glob) (.limitExceeded .retainedBytes)
      .page fun e => e.a == 12 && e.b == 11))
  f := f + (← expect "maxRetainedBytes 12 accepted"
    ((decodeFile { maxRetainedBytes := 12 } glob).toBool))
  -- a halftone region whose dictionary is not stored: malformed (segment, a = 2, b = 1)
  let fileS := mkFile ([pi, pdS, seg 2 .immediateHalftone 1 (htData ht pd vals) (refs := [1])]
    ++ tail) 1
  match parseFile Limits.default fileS >>= fun pf => validate Limits.default pf with
  | .ok s =>
    f := f + (← expect "halftone region, dictionary not stored → malformed (a = 2, b = 1)"
      (match s.nodes[2]? with
       | some n => failsWith (Control.referredPatterns {} n) .malformed .segment
           fun e => e.a == 2 && e.b == 1
       | none => false))
  | .error e => f := f + (← expect s!"halftone structure: {errorLine e}" false)
  return f

/-! ## 3. Corpus -/

/-- Segment type codes the decoder supports: every type but the colour palette (54) —
symbol dictionaries and text regions (5.6), pattern dictionaries and halftone regions (6.5),
generic regions, intermediate included, refinement regions, page information, end of page,
stripe and file, profiles, code tables, extension (4.7). -/
def supportedTypes : List Nat :=
  [0, 4, 6, 7, 16, 20, 22, 23, 36, 38, 39, 40, 42, 43, 48, 49, 50, 51, 52, 53, 62]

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
  [ ("lenient_failing_region.jbig2", lenId, none),
    ("lenient_symbol_out_of_range.jbig2", lenId, none),
    ("lenient_missing_final_oob.jbig2", lenOob, none),
    ("lenient_missing_final_oob_huffman.jbig2", lenOob, none),
    ("lenient_missing_reference.jbig2", "hayro lenient: missing referred segment \
      (segmentGraph); 7.4 decides", none),
    ("malformed_symbol_dictionary_garbage_data.jbig2", "hayro malformed: refused here as by \
      hayro; jbig2dec decodes something", none),
    ("malformed_huffman_value_out_of_range.jbig2", "hayro malformed: Huffman values are \
      unbounded Int here; hayro refuses > 32 bits, jbig2dec the table", none) ]

/-- The halftone streams of 6.5 on which we and jbig2dec 0.20 disagree (the reasons of
`scripts/diff-pages.py`, abridged). hayro's `halftone_*` streams code one of two images
(jbig2dec decodes them from `halftone.jbig2` and `halftone_tiles_replace.jbig2`); SerenityOS's
`bitmap-halftone-*` code the image of `bitmap.jbig2`. -/
def halftoneDeviations : List (String × String × Option String) :=
  let defPix := "jbig2dec fills a region with HDEFPIXEL = 1 with the byte 0x01 (memset)"
  let nyi20 := "jbig2dec does not keep an intermediate halftone region (20) for 42"
  let wide := "jbig2dec refuses HDPW > 128 (A1 = -HDPW in an int8); accepted here"
  let lenient (r : String) := s!"hayro lenient: {r} (segmentGraph); 7.4 decides"
  [ ("halftone_tiles_and.jbig2", defPix, some "halftone_tiles_replace.jbig2"),
    ("halftone_tiles_xnor.jbig2", defPix, some "halftone_tiles_replace.jbig2"),
    ("halftone_combination_operators.jbig2", defPix, some "halftone_tiles_replace.jbig2"),
    ("composite_page_default_pixel_and.jbig2", defPix,
      some "composite_page_default_pixel_replace.jbig2"),
    ("bitmap-halftone-composite.jbig2", defPix, some "bitmap.jbig2"),
    ("halftone_then_refine.jbig2", nyi20, some "halftone.jbig2"),
    ("halftone_then_refine_default_pixel.jbig2", nyi20 ++ "; " ++ defPix,
      some "halftone.jbig2"),
    ("bitmap-halftone-refine.jbig2", nyi20, some "bitmap.jbig2"),
    ("halftone_pattern_width_129.jbig2", wide, some "halftone_pattern_width_128.jbig2"),
    ("halftone_pattern_width_255.jbig2", wide, some "halftone_pattern_width_128.jbig2"),
    ("halftone_single_pattern.jbig2", "jbig2dec decodes one plane when HNUMPATS = 1 (no data)",
      some "halftone_single_pattern_mmr.jbig2"),
    ("memory_halftone_grid.jbig2", "hayro memory: 2^20 cells, no coded data: decoded here \
      (MQ reads 0xFF past the end), jbig2dec refuses an empty arithmetic decoder", none),
    ("lenient_gray_value_out_of_range.jbig2", "hayro lenient: grey value > GRAYMAX is \
      malformed here (halftone b = 3), jbig2dec clamps; 7.4 decides", none),
    ("lenient_end_of_page_of_previous_page.jbig2", lenient "end of page of an earlier page",
      none),
    ("lenient_page_count_mismatch.jbig2", lenient "page count mismatch", none),
    ("lenient_page_without_end_of_page.jbig2", lenient "page without end of page", none) ]

/-- The T.89 striped halftone streams: each halftone region refers to the pattern dictionary
with retention bit 0 (7.2.4), so the second refers to a released segment. The strict decoder
must refuse them (`segmentGraph`); with `deadRefs := true` the pages must equal jbig2dec's
(progress.md Gotchas 1.6; 7.4 decides the default). -/
def deadRefsStreams : List String :=
  ["200-10-0", "200-10-45", "200-2-0", "200-20-0", "200-20-45", "200-3-0", "200-3-45",
   "200-4-0", "200-4-45", "200-5-0", "200-5-45", "200-6-0", "200-6-45", "200-8-0",
   "200-8-45"].map (· ++ "-stripe.jb2")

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
      7.4 decides", none) ] ++ refineDeviations ++ symbolDeviations ++ halftoneDeviations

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
      if deadRefsStreams.contains name then
        let lenient := decodeFile Limits.default d { graph := { deadRefs := true } }
        let ok := failsWith ours .malformed .segmentGraph && !refFails &&
          lenient.toOption.map pbmFile == some out
        if ok then
          nKnown := nKnown + 1
          IO.println s!"    known deviation {name}: refused (7.2.4); with deadRefs = jbig2dec"
        else f := f + (← expect s!"{g}/{name}: strict refusal, deadRefs = jbig2dec" false)
        continue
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

/-- jbig2dec 0.20's document hash of `annex-h.jbig2` (`jbig2dec --hash`: SHA-1 of the three
page rasters). -/
def annexHHash : String := "0f02dd30c038e397a2ed1e8d0d0dcbdbb4b94ff7"

/-- Annex H.1 (`annex-h.jbig2`), the whole file: a global symbol dictionary, per-page
symbol dictionaries, text, generic, pattern dictionary and halftone regions on three pages;
the document hash is jbig2dec's (`annexHHash`) and, when jbig2dec is installed, the pages
equal its PBM output. -/
def annexHCheck : IO Nat := do
  let p : System.FilePath := "corpus/files/jbig2dec/annex-h.jbig2"
  if !(← p.pathExists) then return 0
  let ours := decodeFile Limits.default (← IO.FS.readBinFile p)
  let mut f ← expect "annex-h: three pages, jbig2dec's document hash" (match ours with
    | .ok pages => pages.size == 3 && sha1 (rasters pages) == annexHHash
    | .error _ => false)
  if !(← haveJbig2dec) then return f
  let ref ← runJbig2dec p
  f := f + (← expect "annex-h: pages = jbig2dec's"
    (match ours, ref with
     | .ok pages, some (0, out, _) => pbmFile pages == out
     | _, _ => false))
  return f

/-- Streams that dominate the full walk's time (task 6.8, measured compiled): jbig2dec 0.20
takes ~80 s on `lenient_failing_region` (warns "too many NINSTANCES") and ~22 s on
`malformed_symbol_dictionary_garbage_data`, on which our decoder formerly took ~80 s before refusing
it. Walked only with `JBIG2_CORPUS=1`. -/
def slowStreams : List String :=
  ["lenient_failing_region.jbig2", "malformed_symbol_dictionary_garbage_data.jbig2"]

/-- Streams that decode as jbig2dec does, walked by default: the Annex H.1 file, a 1728×2339
text page (`042_1`), halftone (`amb_1`, T.89 `200-2-0`) and lossless generic pages, and one
generic, MMR, symbol/text, refinement, halftone and striped stream of hayro and SerenityOS
(among them the oracles of the deviations in `defaultSample`). -/
def agreeSample : List String :=
  [ "annex-h.jbig2", "042_1.jb2", "amb_1.jb2", "200-2-0.jb2", "200-lossless.jb2",
    "generic_template0.jbig2", "generic_mmr.jbig2", "symbol.jbig2", "text_refine.jbig2",
    "halftone.jbig2", "halftone_tiles_replace.jbig2", "halftone_single_pattern_mmr.jbig2",
    "bitmap.jbig2", "bitmap-mmr.jbig2", "bitmap-symbol-refine.jbig2", "bitmap-halftone.jbig2",
    "bitmap-stripe.jbig2", "bitmap-composite-and-xnor.jbig2" ]

/-- The default corpus sample (module doc): `agreeSample`, for each distinct reason of
`knownDeviations` its first stream not in `slowStreams` (so every deviation mechanism, with
and without an oracle stream, stays exercised), the first T.89 striped stream and the
streams jbig2dec does not terminate on. -/
def defaultSample : List String := Id.run do
  let mut reasons : List String := []
  let mut picked : List String := []
  for (n, r, _) in knownDeviations do
    if slowStreams.contains n || reasons.contains r then continue
    reasons := r :: reasons
    picked := n :: picked
  return agreeSample ++ picked.reverse ++ deadRefsStreams.take 1 ++ jbig2decLoops

/-- Whether the whole corpus is walked: `JBIG2_CORPUS=1` (CI sets it). -/
def corpusFull : IO Bool := return (← IO.getEnv "JBIG2_CORPUS") == some "1"

/-- The corpus part: every stream with `JBIG2_CORPUS=1`, else `defaultSample`. -/
def runCorpus : IO Nat := do
  if ← corpusFull then runCorpusWith fun _ => true
  else
    IO.println s!"  decode: corpus sample of {defaultSample.length} names \
      (JBIG2_CORPUS=1 walks every stream)"
    runCorpusWith (defaultSample.contains ·)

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
  f := f + (← retainedChecks)
  f := f + (← symbolCodeChecks)
  f := f + (← symbolTextChecks)
  f := f + (← halftoneChecks)
  f := f + (← runCorpus)
  f := f + (← annexHCheck)
  return f

end JBIG2.Tests.Decode
