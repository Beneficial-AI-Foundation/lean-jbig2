import Tests.Decode
import JBIG2Spec.Decode

/-!
# Tests: the complete control procedure (task 7.2)

Plan.md §5.2 "Segments and pages"; T.88 7.1, 7.2.4, 7.2.6, 7.4.12, 7.4.14–15, clause 8,
Annex D.1/D.2 (see `docs/audit/profile.md`). Hand-built files reuse the builders of
`Tests/Decode.lean` (segment headers from `Encode.serialiseHeader`, generic regions from
`Encode.Generic`/`Encode.Mmr`, the hand-coded Huffman symbol dictionary and the text region
of `Encode.Text.encodeHuffman`).

1. **Multi-page and interleaved pages** (`interleavedChecks`): three pages whose segments
   interleave (page information of pages 1 and 2 before any region, regions of page 2
   before those of page 1, end of page 2 before end of page 1), in the sequential and the
   random-access organisation: each region lands on its own page, the pages come out in the
   order of their page information segments; with `pages := .only 2` only page 2; the
   decoded-bytes bound counts every open page's buffer; `maxPages`.
2. **Global segments shared by several pages** (`globalChecks`): one global Huffman symbol
   dictionary (page 0) used by text regions on three pages (sequential and random access):
   each page is the text region; the dictionary is stored once (one store entry) while the
   pages use it, kept after the pages end while retained, and released by the last
   referring segment's retention bit 0.
3. **Retention keeps memory bounded** (`retentionChecks`): a 40-page file with one symbol
   dictionary per page decodes under `maxRetainedBytes` = one dictionary + one page buffer
   (18 bytes), and the store is empty at the end; the same dictionaries made global and
   retained exceed that bound on the second page; global and released by the text region's
   retention bit, they stay within it; two interleaved pages need two pages' worth.
4. **End of stripe on several pages** (`stripeChecks`): two striped pages of unknown height,
   interleaved, each finished at its own last end row + 1; a page without end of stripe
   still fails (`b = 6`) while the other page is fine.
5. **Profiles and extensions** (`extensionChecks`): profile 1 with terminated comments,
   extension flags and retention. `malformedMetadata` tests malformed-input policy
   separately. Both presets and both decoders check pixels or exact metadata errors.
6. **jbig2dec** (when installed): selected hand-built files of 2–5 without interleaving
   give jbig2dec's pages (`jbig2dec -t pbm -o`); for the interleaved file jbig2dec 0.20
   keeps one current page and draws the regions on the wrong page (a recorded deviation, not
   checked).
7. **Corpus** (skipped when `corpus/files` is absent): the multi-page streams (`annex-h` in
   the jbig2dec and SerenityOS groups, hayro `file_pages`) decode to jbig2dec's pages and,
   converted to the random-access organisation (`toRandomAccess`: headers first, then data),
   to the same pages; the hayro multi-page `lenient_*` streams are refused by the structure
   check (`segmentGraph`; 7.4 triages them). With `JBIG2_CORPUS=1` every stream of the four
   groups with two or more page information segments is walked the same way.
-/

namespace JBIG2.Tests.Control

open JBIG2
open JBIG2.Tests.Decode

/-! ## Helpers -/

/-- Runs one named check, printing a line on failure; returns 1 on failure, 0 on success. -/
def check (name : String) (ok : Bool) : IO Nat := do
  if ok then return 0
  IO.eprintln s!"  FAIL control: {name}"
  return 1

/-- The pages of `x` as (number, width, height) triples, `none` on an error. -/
def shapes (x : Except Error (Array Page)) : Option (List (Nat × Nat × Nat)) :=
  x.toOption.map fun ps => ps.toList.map fun p => (p.number, p.bitmap.width, p.bitmap.height)

/-- Runs jbig2dec on `bytes` (written to a temporary file): its PBM output, `none` when it
is not installed, fails or warns `FATAL`. -/
def jbig2decPages (bytes : ByteArray) : IO (Option ByteArray) := do
  if !(← haveJbig2dec) then return none
  let (h, tmp) ← IO.FS.createTempFile
  h.write bytes
  h.flush
  let r ← runJbig2dec tmp
  try IO.FS.removeFile tmp catch _ => pure ()
  return match r with
    | some (0, out, err) => if out.size == 0 || (err.splitOn "FATAL").length > 1 then none
        else some out
    | _ => none

/-- Compares our pages of a file with jbig2dec's (skipped, returning 0, when jbig2dec is not
installed). -/
def sameAsJbig2dec (name : String) (bytes : ByteArray) : IO Nat := do
  if !(← haveJbig2dec) then return 0
  let ours := (decodeFile Limits.default bytes).toOption.map pbmFile
  let ref ← jbig2decPages bytes
  check s!"{name}: pages = jbig2dec's" (ours.isSome && ours == ref)

/-- The same file in the random-access organisation (T.88 D.2): the file header with the
sequential bit cleared, every segment header, then every data part. The header list must end
with an end of file segment (D.2: it is what ends the headers): one is added when the file
has none (a sequential file may end without it). `none` when the input
does not parse as a sequential file or has a segment of unknown data length (not allowed in
the random-access organisation). -/
def toRandomAccess (bytes : ByteArray) : Option ByteArray := do
  let pf ← (parseFile Limits.default bytes).toOption
  let fhd ← pf.header
  if fhd.organisation != .sequential then none
  if pf.segments.any (·.header.dataLength.isNone) then none
  let first ← pf.segments[0]?
  let fh := bytes.extract 0 first.headerStart
  let flags := fh[8]?.getD 0
  let fh := fh.set! 8 (flags &&& 0xFE)
  -- the bytes after the last data part (after an end of file segment) stay at the end
  let hdrs := pf.segments.foldl (fun acc s => acc ++ bytes.extract s.headerStart s.dataStart)
    ByteArray.empty
  let last ← pf.segments.back?
  let hdrs := if last.header.type == .endOfFile then hdrs
    else hdrs ++ pack (segHeader (last.header.number + 1) .endOfFile 0 (some 0))
  let datas := pf.segments.foldl
    (fun acc s => acc ++ bytes.extract s.dataStart (s.dataStart + s.dataLen)) ByteArray.empty
  return fh ++ hdrs ++ datas ++ bytes.extract (pf.segments.foldl
    (fun m s => max m (s.dataStart + s.dataLen)) 0) bytes.size

/-- The page of a hand-built text region (`Tests.Decode.textData`, 12 × 6 at (0, 0)) on a
`w × h` page of default pixel 0. -/
def textPageIs (p : Page) (w h : Nat) : Bool :=
  let exp := Encode.Text.compose textParams textPlan
  hasPixels p.bitmap w h fun x y => x < 12 && y < 6 && Spec.Bitmap.get exp x y

/-! ## 1. Multi-page and interleaved pages -/

/-- Three interleaved pages (module doc): page 1 (30 × 12, patA at (2, 1)), page 2 (17 × 11,
default pixel 1, patC XOR at (4, 3)), page 3 (16 × 8, patB at (0, 0)). -/
def interleavedSegs : List (List UInt8 × List UInt8) :=
  [seg 0 .pageInfo 1 (pageInfo 30 12),
   seg 1 .pageInfo 2 (pageInfo 17 11 true (op := .xor)),
   seg 2 .immediateGeneric 2 (genericData 13 7 4 3 .xor patC true),
   seg 3 .immediateGeneric 1 (genericData 21 9 2 1 .or patA false),
   seg 4 .endOfPage 2 [],
   seg 5 .pageInfo 3 (pageInfo 16 8),
   seg 6 .immediateGeneric 3 (genericData 16 8 0 0 .or patB false),
   seg 7 .endOfPage 1 [],
   seg 8 .endOfPage 3 [], seg 9 .endOfFile 0 []]

/-- Expected pixels of the interleaved pages. -/
def interE1 (x y : Nat) : Bool := 2 ≤ x && x < 23 && 1 ≤ y && y < 10 && patA (x - 2) (y - 1)
/-- See `interE1`. -/
def interE2 (x y : Nat) : Bool := !(4 ≤ x && 3 ≤ y && y < 10 && patC (x - 4) (y - 3))

/-- Multi-page and interleaved checks (module doc, 1). -/
def interleavedChecks : IO Nat := do
  let mut f := 0
  for random in [false, true] do
    let file := mkFile interleavedSegs 3 random
    f := f + (← check s!"interleaved pages (random access {random})"
      (match decodeFile Limits.default file with
       | .ok #[p1, p2, p3] =>
         p1.number == 1 && p2.number == 2 && p3.number == 3 && p2.defaultPixel &&
         hasPixels p1.bitmap 30 12 interE1 && hasPixels p2.bitmap 17 11 interE2 &&
         hasPixels p3.bitmap 16 8 patB
       | _ => false))
    f := f + (← check s!"interleaved: page selection 2 (random access {random})"
      (match decodeFile Limits.default file { pages := .only 2 } with
       | .ok #[p2] => p2.number == 2 && hasPixels p2.bitmap 17 11 interE2
       | _ => false))
    f := f + (← check s!"interleaved: page selection 3 (random access {random})"
      (match decodeFile Limits.default file { pages := .only 3 } with
       | .ok #[p3] => p3.number == 3 && hasPixels p3.bitmap 16 8 patB
       | _ => false))
  -- the same pages, not interleaved: identical output
  let plain := [seg 0 .pageInfo 1 (pageInfo 30 12),
    seg 3 .immediateGeneric 1 (genericData 21 9 2 1 .or patA false), seg 7 .endOfPage 1 [],
    seg 10 .pageInfo 2 (pageInfo 17 11 true (op := .xor)),
    seg 12 .immediateGeneric 2 (genericData 13 7 4 3 .xor patC true), seg 14 .endOfPage 2 [],
    seg 15 .pageInfo 3 (pageInfo 16 8),
    seg 16 .immediateGeneric 3 (genericData 16 8 0 0 .or patB false),
    seg 18 .endOfPage 3 [], seg 19 .endOfFile 0 []]
  f := f + (← check "interleaved = the same pages not interleaved"
    (match decodeFile Limits.default (mkFile interleavedSegs 3),
        decodeFile Limits.default (mkFile plain 3) with
     | .ok a, .ok b => pbmFile a == pbmFile b
     | _, _ => false))
  f := f + (← sameAsJbig2dec "three pages, not interleaved" (mkFile plain 3))
  f := f + (← sameAsJbig2dec "three pages, not interleaved, random access" (mkFile plain 3 true))
  -- decoded bytes count the open pages: pages 1 (4 × 12 = 48 bytes) and 2 (3 × 11 = 33) are
  -- open together when page 2 is allocated: 81 bytes
  f := f + (← check "maxDecodedBytes 80: two open pages (81 bytes) → limitExceeded (a = 81)"
    (failsWith (decodeFile { maxDecodedBytes := 80 } (mkFile interleavedSegs 3))
      (.limitExceeded .decodedBytes) .page fun e => e.a == 81 && e.b == 80))
  -- page 3 (16 bytes) opens after page 2 ended, page 1 still open: 33 + 48 + 16 = 97
  f := f + (← check "maxDecodedBytes 96: 97 bytes in all → limitExceeded"
    (failsWith (decodeFile { maxDecodedBytes := 96 } (mkFile interleavedSegs 3))
      (.limitExceeded .decodedBytes) .page fun e => e.a == 97))
  f := f + (← check "maxDecodedBytes 97: accepted"
    ((decodeFile { maxDecodedBytes := 97 } (mkFile interleavedSegs 3)).toBool))
  -- the number of pages (and so of open pages) is bounded by maxPages: the file header's
  -- page count (stage file), or the page information segments (segmentGraph) when the
  -- header does not give it
  f := f + (← check "maxPages 2: three pages → limitExceeded (pages, file)"
    (failsWith (decodeFile { maxPages := 2 } (mkFile interleavedSegs 3))
      (.limitExceeded .pages) .file fun e => e.a == 3 && e.b == 2))
  let noCount := pack (Encode.serialiseFileHeader
      { organisation := .sequential, extTemplates := false, pageCount := none } ++
    (interleavedSegs.map fun (h, d) => h ++ d).flatten)
  f := f + (← check "maxPages 2, page count unknown: limitExceeded (pages, segmentGraph)"
    (failsWith (decodeFile { maxPages := 2 } noCount) (.limitExceeded .pages) .segmentGraph
      fun e => e.a == 3 && e.b == 2))
  f := f + (← check "page count unknown: the three pages decode"
    (shapes (decodeFile Limits.default noCount) == some [(1, 30, 12), (2, 17, 11), (3, 16, 8)]))
  -- an end of page of an unopened page, a region after its page ended: refused by validate
  let afterEnd := [seg 0 .pageInfo 1 (pageInfo 16 8), seg 1 .pageInfo 2 (pageInfo 16 8),
    seg 2 .endOfPage 1 [], seg 3 .immediateGeneric 1 (genericData 16 8 0 0 .or patB false),
    seg 4 .endOfPage 2 [], seg 5 .endOfFile 0 []]
  f := f + (← check "a region of page 1 after its end of page (page 2 open) → segmentGraph"
    (failsWith (decodeFile Limits.default (mkFile afterEnd 2)) .malformed .segmentGraph))
  return f

/-! ## 2. Global segments shared by several pages -/

/-- A text page `p` (`w × h`) whose text region (segment `num + 1`) refers to the dictionary
`dict` with retention bit `keep` for it. -/
def textPageSegs (num p w h dict : Nat) (keep : Bool) : List (List UInt8 × List UInt8) :=
  [seg num .pageInfo p (pageInfo w h),
   seg (num + 1) .immediateText p textData (refs := [dict]) (retain := ret false keep),
   seg (num + 2) .endOfPage p []]

/-- A global dictionary (segment 0) and three text pages using it (12 × 6, 16 × 8,
20 × 10); the last text region's retention bit for the dictionary is `lastKeep`. -/
def globalFile (lastKeep : Bool) (random : Bool := false) : ByteArray :=
  mkFile ([seg 0 .symbolDict 0 huffDictData (retain := ret true false)] ++
    textPageSegs 1 1 12 6 0 true ++ textPageSegs 4 2 16 8 0 true ++
    textPageSegs 7 3 20 10 0 lastKeep ++ [seg 10 .endOfFile 0 []]) 3 random

/-- Global segment checks (module doc, 2). -/
def globalChecks : IO Nat := do
  let mut f := 0
  for random in [false, true] do
    f := f + (← check s!"global dictionary used by three pages (random access {random})"
      (match decodeFile Limits.default (globalFile true random) with
       | .ok #[p1, p2, p3] => textPageIs p1 12 6 && textPageIs p2 16 8 && textPageIs p3 20 10
       | _ => false))
  -- the store while page 2 is open (after its text region, node 5): the dictionary once
  match walkFile Limits.default (globalFile true) 6 with
  | .ok st => f := f + (← check "global dictionary stored once (one entry, 6 bytes)"
      (st.store.size == 1 && st.retained == 6 &&
        (match st.stored? 0 with | some (.dict d) => d.symbols.size == 2 | _ => false)))
  | .error e => f := f + (← check s!"global store: {errorLine e}" false)
  match walkFile Limits.default (globalFile true), walkFile Limits.default (globalFile false) with
  | .ok st, .ok st' =>
    f := f + (← check "global dictionary kept after the pages end while retained"
      (st.store.size == 1 && st.pages.size == 3))
    f := f + (← check "global dictionary released by the last reference's retention bit 0"
      (st'.store.isEmpty && st'.retained == 0 && st'.pages.size == 3))
  | _, _ => f := f + (← check "global retention: decode failed" false)
  f := f + (← sameAsJbig2dec "global dictionary, three pages" (globalFile true))
  f := f + (← sameAsJbig2dec "global dictionary, three pages, random access"
    (globalFile true true))
  return f

/-! ## 3. Retention keeps memory bounded -/

/-- `n` text pages (12 × 6), each with its own dictionary, after the page information (so
that the dictionary is stored while the page buffer exists): page-local (`global = false`) or
global (page 0), retained (retention bit 1) and referred to with retention bit `keepRef`. -/
def manyPages (n : Nat) (global keepRef : Bool) : ByteArray :=
  let segs := (List.range n).map fun k =>
    let b := 4 * k
    [seg b .pageInfo (k + 1) (pageInfo 12 6),
     seg (b + 1) .symbolDict (if global then 0 else k + 1) huffDictData
       (retain := ret true false),
     seg (b + 2) .immediateText (k + 1) textData (refs := [b + 1]) (retain := ret false keepRef),
     seg (b + 3) .endOfPage (k + 1) []]
  mkFile (segs.flatten ++ [seg (4 * n) .endOfFile 0 []]) n

/-- Retention checks (module doc, 3): one dictionary (6 bytes) + one page buffer (12 bytes) =
18 bytes. -/
def retentionChecks : IO Nat := do
  let mut f := 0
  let L : Limits := { maxRetainedBytes := 18 }
  f := f + (← check "40 pages with per-page dictionaries under maxRetainedBytes 18"
    (match decodeFile L (manyPages 40 false true) with
     | .ok ps => ps.size == 40 && ps.all fun p => textPageIs p 12 6
     | .error _ => false))
  match walkFile Limits.default (manyPages 40 false true) with
  | .ok st => f := f + (← check "per-page dictionaries: store empty after the last page"
      (st.store.isEmpty && st.retained == 0 && st.pages.size == 40))
  | .error e => f := f + (← check s!"per-page store: {errorLine e}" false)
  -- the bound is tight: 17 bytes refuse the first dictionary
  f := f + (← check "maxRetainedBytes 17: one dictionary + page = 18 → limitExceeded"
    (failsWith (decodeFile { maxRetainedBytes := 17 } (manyPages 40 false true))
      (.limitExceeded .retainedBytes) .page fun e => e.a == 18))
  -- global dictionaries kept by their references accumulate: page 2 needs 6 + 6 + 12
  f := f + (← check "40 global retained dictionaries → limitExceeded on page 2 (a = 24)"
    (failsWith (decodeFile L (manyPages 40 true true)) (.limitExceeded .retainedBytes) .page
      fun e => e.a == 24 && e.b == 18))
  match walkFile Limits.default (manyPages 40 true true) with
  | .ok st => f := f + (← check "global retained dictionaries: 40 stored (240 bytes)"
      (st.store.size == 40 && st.retained == 240))
  | .error e => f := f + (← check s!"global retained store: {errorLine e}" false)
  -- global dictionaries released by the text region's retention bit 0 stay within 18 bytes
  f := f + (← check "40 global dictionaries released by retention → within 18 bytes"
    (match decodeFile L (manyPages 40 true false) with
     | .ok ps => ps.size == 40 && ps.all fun p => textPageIs p 12 6
     | .error _ => false))
  match walkFile Limits.default (manyPages 40 true false) with
  | .ok st => f := f + (← check "released global dictionaries: store empty at the end"
      (st.store.isEmpty && st.retained == 0))
  | .error e => f := f + (← check s!"released store: {errorLine e}" false)
  -- two interleaved pages, each with its dictionary: two pages' worth (36 bytes)
  let two := mkFile [seg 0 .pageInfo 1 (pageInfo 12 6), seg 1 .pageInfo 2 (pageInfo 12 6),
    seg 2 .symbolDict 1 huffDictData (retain := ret true false),
    seg 3 .symbolDict 2 huffDictData (retain := ret true false),
    seg 4 .immediateText 2 textData (refs := [3]) (retain := ret false true),
    seg 5 .immediateText 1 textData (refs := [2]) (retain := ret false true),
    seg 6 .endOfPage 1 [], seg 7 .endOfPage 2 [], seg 8 .endOfFile 0 []] 2
  f := f + (← check "two interleaved pages with dictionaries: 36 bytes accepted"
    (match decodeFile { maxRetainedBytes := 36 } two with
     | .ok #[p1, p2] => p1.number == 1 && p2.number == 2 && textPageIs p1 12 6 &&
         textPageIs p2 12 6
     | _ => false))
  f := f + (← check "two interleaved pages with dictionaries: 35 bytes → limitExceeded"
    (failsWith (decodeFile { maxRetainedBytes := 35 } two) (.limitExceeded .retainedBytes)
      .page fun e => e.a == 36))
  f := f + (← sameAsJbig2dec "40 pages with per-page dictionaries" (manyPages 40 false true))
  f := f + (← sameAsJbig2dec "40 pages with global dictionaries" (manyPages 40 true false))
  return f

/-! ## 4. End of stripe on several pages -/

/-- Segments numbered in stream order (the file organisations need increasing numbers). -/
def numbered (xs : List (Nat → List UInt8 × List UInt8)) : List (List UInt8 × List UInt8) :=
  xs.zipIdx.map fun (g, k) => g k

/-- Two striped pages of unknown height (maximum stripe 8), interleaved: page 1 (19 wide)
gets an unknown-length MQ region of 8 rows, end of stripe 7, an MMR region of 5 rows at
y = 8, end of stripe 12 (→ 19 × 13); page 2 (10 wide) an MMR region of 8 rows, end of
stripe 7 (→ 10 × 8; jbig2dec's page is at least one maximum stripe tall, Gotchas 3.9, so
the stripe is a full one). With `eos2 = false` page 2 has no end of stripe. -/
def stripedSegs (eos2 : Bool := true) (interleave : Bool := true) :
    List (List UInt8 × List UInt8) :=
  let pi1 := fun k => seg k .pageInfo 1 (pageInfo 19 unknownPageHeight false true 8)
  let p1 := [fun k => seg k .immediateGeneric 1 (genericData 19 8 0 0 .or patA false true) true,
    fun k => seg k .endOfStripe 1 (be32 7)]
  let p1b := [fun k => seg k .immediateGeneric 1 (genericData 19 5 0 8 .or patB true),
    fun k => seg k .endOfStripe 1 (be32 12), fun k => seg k .endOfPage 1 []]
  let pi2 := fun k => seg k .pageInfo 2 (pageInfo 10 unknownPageHeight false true 8)
  let p2 := [fun k => seg k .immediateGeneric 2 (genericData 10 8 0 0 .or patC true)] ++
    (if eos2 then [fun k => seg k .endOfStripe 2 (be32 7)] else []) ++
    [fun k => seg k .endOfPage 2 []]
  let body := if interleave then [pi1] ++ p1 ++ [pi2] ++ p1b ++ p2
    else [pi1] ++ p1 ++ p1b ++ [pi2] ++ p2
  numbered (body ++ [fun k => seg k .endOfFile 0 []])

/-- End-of-stripe checks (module doc, 4). -/
def stripeChecks : IO Nat := do
  let mut f := 0
  let e1 := fun x y => if y < 8 then patA x y else patB x (y - 8)
  for inter in [true, false] do
    f := f + (← check s!"two striped pages of unknown height (interleaved {inter})"
      (match decodeFile Limits.default (mkFile (stripedSegs true inter) 2) with
       | .ok #[p1, p2] => hasPixels p1.bitmap 19 13 e1 && hasPixels p2.bitmap 10 8 patC
       | _ => false))
  f := f + (← check "striped page 2 without end of stripe → malformed (page, b = 6)"
    (failsWith (decodeFile Limits.default (mkFile (stripedSegs false) 2)) .malformed .page
      (·.b == 6)))
  f := f + (← check "striped page 2 without end of stripe: page 1 alone decodes"
    (shapes (decodeFile Limits.default (mkFile (stripedSegs false) 2) { pages := .only 1 }) ==
      some [(1, 19, 13)]))
  f := f + (← sameAsJbig2dec "two striped pages of unknown height, not interleaved"
    (mkFile (stripedSegs true false) 2))
  return f

/-! ## 5. Profiles and extensions -/

/-- A terminated single-byte comment (7.4.15.1), including the extra zero after the pair. -/
def comment (num page : Nat) (refs : List Nat := []) (retain : List Bool := ret false false) :
    List UInt8 × List UInt8 :=
  seg num .extension page (be32 extSingleByteComment ++ [65, 0, 66, 0, 0]) (refs := refs)
    (retain := retain)

private abbrev Part := List UInt8 × List UInt8

private def profiles (n page : Nat) (ids : List Nat) : Part :=
  seg n .profiles page (be32 ids.length ++ ids.flatMap be32)

private def metadataFile (before after : List Part) : ByteArray :=
  mkFile (before ++ [seg 2 .pageInfo 1 (pageInfo 16 8)] ++ after ++
    [seg 6 .immediateLosslessGeneric 1 (genericData 16 8 0 0 .or patC false),
     seg 7 .endOfPage 1 [], seg 8 .endOfFile 0 []]) 1

-- Compare both entry points with the expected pixels or complete diagnostic.
private def checkMetadata (name : String) (bytes : ByteArray)
    (expected : Except Error Spec.Bitmap := .ok (Spec.Bitmap.ofFn 16 8 patC)) : IO Nat := do
  let mut f := 0
  for (mode, opt) in [("strict", DecodeOptions.strict), ("lenient", .lenient)] do
    let fast := (decodeFile Limits.default bytes opt).map (Array.map Page.toSpec)
    for (api, out) in [("fast", fast), ("spec", Spec.decodeFile Limits.default bytes opt)] do
      let ok := match expected, out with
        | .ok b, .ok #[p] => p.number == 1 && p.bitmap == b
        | .error e, .error actual => e == actual
        | _, _ => false
      f := f + (← check s!"{name} ({mode}, {api})" ok)
  return f

private def dictionaryFile (mid : List Part) : ByteArray :=
  mkFile ([seg 0 .symbolDict 0 huffDictData (retain := ret true false)] ++ mid ++
    [seg 3 .pageInfo 1 (pageInfo 12 6),
     seg 4 .immediateText 1 textData (refs := [0]) (retain := ret false true),
     seg 5 .endOfPage 1 [], seg 6 .endOfFile 0 []]) 1

private def shortComment (num page : Nat) (refs : List Nat := [])
    (retain : List Bool := ret false false) : Part :=
  seg num .extension page (be32 extSingleByteComment ++ [65, 0, 66, 0]) (refs := refs)
    (retain := retain)

private def necessaryFile (word : Nat) : ByteArray :=
  mkFile [seg 0 .pageInfo 1 (pageInfo 16 8),
    seg 1 .extension 1 (be32 word ++ [1, 2, 3]), seg 2 .endOfPage 1 [],
    seg 3 .endOfFile 0 []] 1

-- Invalid under 7.4.12 or 7.4.14–15. These fixtures pin reader tolerances (6.1).
private def malformedMetadata : IO Nat := do
  let mut f := 0
  let globalOne := profiles 0 0 [1]
  for (name, bytes) in [
      ("late global list", metadataFile [comment 0 0, profiles 1 0 [1]] []),
      ("second global list", metadataFile [globalOne, profiles 1 0 [1]] []),
      ("page list only", metadataFile [] [profiles 3 1 [1]]),
      ("duplicate page lists", metadataFile [globalOne] [profiles 3 1 [1], profiles 4 1 [1]]),
      ("page omits global ID", metadataFile [profiles 0 0 [1, 2]] [profiles 3 1 [1]]),
      ("profile 5 with arithmetic generic", metadataFile [profiles 0 0 [5]] []),
      ("comment missing final zero", metadataFile [] [shortComment 3 1])] do
    f := f + (← checkMetadata s!"tolerated {name}" bytes)
  -- Keep the original combined malformed fixtures as regression cases.
  let late := dictionaryFile [profiles 1 0 [1, 3], shortComment 2 0 [0] (ret false true)]
  let ref := decodeFile Limits.default (dictionaryFile [])
  f := f + (← check "late list, Huffman despite profile 3, short comment"
    (match ref, decodeFile Limits.default late with
     | .ok a, .ok b => a.size == 1 && pbmFile a == pbmFile b && a.all (textPageIs · 12 6)
     | _, _ => false))
  f := f + (← checkMetadata "tolerated late list and short comment" late
    (.ok (Encode.Text.compose textParams textPlan)))
  let onPage := mkFile [seg 0 .pageInfo 1 (pageInfo 16 8), profiles 1 1 [],
    shortComment 2 1, seg 3 .extension 1 (be32 0x00001234 ++ [1, 2, 3]),
    seg 4 .immediateGeneric 1 (genericData 16 8 0 0 .or patC false),
    seg 5 .endOfPage 1 [], seg 6 .endOfFile 0 []] 1
  f := f + (← checkMetadata "tolerated page-only empty list and short comment" onPage)
  f := f + (← sameAsJbig2dec "malformed profiles and comment tolerated" onPage)
  -- Count is at 13 + 11. Length violations fail before any ID list is built.
  f := f + (← checkMetadata "short profiles"
    (metadataFile [seg 0 .profiles 0 (be32 2 ++ be32 1)] [])
    (.error (.truncated .segment 28 8 4)))
  f := f + (← checkMetadata "excess profiles"
    (metadataFile [seg 0 .profiles 0 (be32 0 ++ be32 1)] [])
    (.error (.malformed .segment 28 4 0)))
  -- Necessary without the mandatory reserved bit (7.4.14).
  f := f + (← checkMetadata "invalid necessary" (necessaryFile 0x80001234)
    (.error (.unsupported .segment 54 0x80001234)))
  return f

/-- Profile and extension checks (module doc, 5). -/
def extensionChecks : IO Nat := do
  let mut f := 0
  -- A leading global list, a single page list containing every global ID,
  -- and one terminated A=B pair in each of the two comment encodings.
  let valid := metadataFile [profiles 0 0 [1], comment 1 0]
    [profiles 3 1 [1], seg 4 .extension 1
      (be32 extMultiByteComment ++ [0, 65, 0, 0, 0, 66, 0, 0, 0, 0])]
  f := f + (← checkMetadata "profile 1 and terminated comments" valid)
  f := f + (← sameAsJbig2dec "profile 1 and terminated comments" valid)
  f := f + (← checkMetadata "opaque private profile ID" (metadataFile [profiles 0 0 [0x01000000]] []))
  f := f + (← checkMetadata "unknown optional extension"
    (metadataFile [] [seg 3 .extension 1 (be32 0x1234 ++ [1, 2, 3])]))
  -- Structurally valid extension type word, with both bits 31 and 29 set.
  f := f + (← checkMetadata "necessary unknown" (necessaryFile 0xA0001234)
    (.error (.unsupported .segment 54 0xA0001234)))
  let kept := dictionaryFile [comment 2 0 [0] (ret false true)]
  f := f + (← checkMetadata "comment retains dictionary" kept
    (.ok (Encode.Text.compose textParams textPlan)))
  -- A clear bit releases the dictionary before the text segment (7.2.4).
  -- Check the terminated comment and the original malformed fixture.
  for (name, release) in [("terminated", comment 2 0 [0] (ret false false)),
      ("short", shortComment 2 0 [0] (ret false false))] do
    let dead := dictionaryFile [release]
    f := f + (← check s!"{name} comment releases dictionary → deadReference"
      (failsWith (decodeFile Limits.default dead) .malformed .segmentGraph
        (fun e => e.a == 4 && e.b == 0)))
    for opt in [{ graph := { deadRefs := true } }, DecodeOptions.lenient] do
      f := f + (← check s!"{name} comment releases dictionary, deadRefs recovers text"
        (match decodeFile Limits.default dead opt with
         | .ok #[p] => textPageIs p 12 6
         | _ => false))
  return f + (← malformedMetadata)

/-! ## 7. Corpus multi-page streams -/

/-- Multi-page streams walked by default (module doc, 7): name and whether it must decode. -/
def defaultMulti : List (String × Bool) :=
  [("jbig2dec/annex-h.jbig2", true),
   ("hayro-jbig2/hayro-jbig2/tests/streams/file_pages.jbig2", true),
   ("hayro-jbig2/hayro-jbig2/tests/streams/lenient_page_count_mismatch.jbig2", false),
   ("hayro-jbig2/hayro-jbig2/tests/streams/lenient_page_without_end_of_page.jbig2", false),
   ("hayro-jbig2/hayro-jbig2/tests/streams/lenient_end_of_page_of_previous_page.jbig2", false)]

/-- The number of page information segments of a file, 0 when it does not parse. -/
def pageInfoCount (bytes : ByteArray) : Nat :=
  match parseFile Limits.default bytes with
  | .ok pf => (pf.segments.filter (·.header.type == .pageInfo)).size
  | .error _ => 0

/-- One multi-page stream: decodes (or is refused by the structure check when `mustDecode`
is false); decoded, its pages equal jbig2dec's and those of its random-access form. -/
def corpusStream (name : String) (bytes : ByteArray) (mustDecode : Bool) : IO Nat := do
  let ours := decodeFile Limits.default bytes
  if !mustDecode then
    return ← check s!"{name}: refused by the structure check (7.4)"
      (failsWith ours .malformed .segmentGraph)
  let mut f ← check s!"{name}: decodes ({pageInfoCount bytes} pages)"
    (match ours with | .ok ps => ps.size == pageInfoCount bytes | _ => false)
  f := f + (← sameAsJbig2dec name bytes)
  match toRandomAccess bytes with
  | some ra =>
    f := f + (← check s!"{name}: random-access form decodes to the same pages"
      (match ours, decodeFile Limits.default ra with
       | .ok a, .ok b => pbmFile a == pbmFile b
       | _, _ => false))
    f := f + (← sameAsJbig2dec s!"{name} (random access)" ra)
  | none => pure ()
  return f

/-- The corpus part (module doc, 7). -/
def corpusChecks : IO Nat := do
  let root : System.FilePath := "corpus/files"
  if !(← root.pathExists) then
    IO.println "  control: corpus/files absent, corpus part skipped"
    return 0
  let mut f := 0
  let mut n := 0
  if ← corpusFull then
    for g in ["jbig2dec", "artifex-tests", "serenity", "hayro-jbig2"] do
      let dir := root / g
      if !(← dir.pathExists) then continue
      let files := (← dir.walkDir).qsort (fun a b => a.toString < b.toString)
      for p in files do
        if p.extension != some "jb2" && p.extension != some "jbig2" then continue
        let bytes ← IO.FS.readBinFile p
        if pageInfoCount bytes < 2 then continue
        let name := p.toString
        let refused := (defaultMulti.find? fun (m, _) => name.endsWith m).map (!·.2)
        f := f + (← corpusStream name bytes (!(refused.getD false)))
        n := n + 1
  else
    for (m, ok) in defaultMulti do
      let p := root / m
      if !(← p.pathExists) then continue
      f := f + (← corpusStream m (← IO.FS.readBinFile p) ok)
      n := n + 1
  IO.println s!"  control: {n} multi-page corpus streams \
    {if ← corpusFull then "(every stream)" else "(default sample; JBIG2_CORPUS=1 for all)"}"
  return f

/-! ## Suite -/

/-- Runs every check; returns the number of failures. -/
def run : IO Nat := do
  let mut f := 0
  f := f + (← interleavedChecks)
  f := f + (← globalChecks)
  f := f + (← retentionChecks)
  f := f + (← stripeChecks)
  f := f + (← extensionChecks)
  f := f + (← corpusChecks)
  return f

end JBIG2.Tests.Control
