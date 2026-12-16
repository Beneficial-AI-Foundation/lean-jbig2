import JBIG2.File
import JBIG2.GenericSegment
import JBIG2Spec.Decode
import JBIG2Encode.File

/-!
# Unit and corpus tests: file organisations (Plan.md §5.2 "Segments and pages"; T.88 Annex D, 7.2.7; task 1.3)

Hand-built streams for each organisation of T.88 Annex D (clause numbers from secondary
sources, see `docs/standard.md`): sequential (D.1), random access (D.2) and embedded with a
globals stream (D.3); the file header flags (D.4.2: reserved bits, colour, the extended
template bit, unknown page count) and the ID string (D.4.1); immediate generic regions of
unknown length (7.2.7) with arithmetic coding (an `FF AC` inside the AT bytes must be
skipped), MMR, template 1 and the extended template; every prefix of a stream (truncation);
the segment and page limits; data readers over the returned ranges.

The corpus part parses every `.jb2`/`.jbig2` file of the `jbig2dec`, `artifex-tests` and
`serenity` groups under `corpus/files` (skipped when absent; run from the repository root)
and hayro-jbig2's three unknown-length streams (plus its lenient intermediate one, which must
be rejected); it reports how many parse and lists the failures.
-/

namespace JBIG2.Tests.File

open JBIG2

/-- Runs one named check, printing a line on failure; returns 1 on failure, 0 on success. -/
def expect (name : String) (ok : Bool) : IO Nat := do
  if ok then return 0
  IO.eprintln s!"  FAIL file: {name}"
  return 1

/-- The error of an `Except`, if any (`Except` has no `BEq` instance). -/
def err? {ε α : Type} : Except ε α → Option ε
  | .ok _ => none
  | .error e => some e

/-- Whether the result is an error of the given kind and stage. -/
def isErr {α : Type} (x : Except Error α) (k : ErrorKind) (st : Stage) : Bool :=
  match x with
  | .error e => e.kind == k && e.stage == st
  | .ok _ => false

/-- A minimal segment header (7.2): number, type, no references, 1-byte page, length
(`0xFFFFFFFF` for unknown). -/
def hdr (num type page len : Nat) : List UInt8 :=
  be32 num ++ [UInt8.ofNat type, 0x00, UInt8.ofNat page] ++ be32 len

/-- A segment header followed by its data. -/
def seg (num type page : Nat) (data : List UInt8) : List UInt8 :=
  hdr num type page data.length ++ data

/-- A file header (D.4) with the given flags byte and, unless bit 1 is set, a page count. -/
def fhdr (flags : Nat) (pages : Nat := 1) : List UInt8 :=
  fileId ++ [UInt8.ofNat flags] ++ (if flags / 2 % 2 = 1 then [] else be32 pages)

/-- 19 bytes of page information data (contents irrelevant here). -/
def pageData : List UInt8 := List.replicate 19 7

/-- Segment summary: number, type code, source, data start, data length. -/
def summary (s : Segment) : Nat × Nat × Source × Nat × Nat :=
  (s.header.number, s.header.type.toCode, s.source, s.dataStart, s.dataLen)

/-- Parses a file given as a byte list. -/
def pf (l : List UInt8) (L : Limits := Limits.default) : Except Error ParsedFile :=
  parseFile L (pack l)

/-- Segment summaries of a successful parse. -/
def sums (x : Except Error ParsedFile) : Option (List (Nat × Nat × Source × Nat × Nat)) :=
  match x with
  | .ok p => some (p.segments.toList.map summary)
  | .error _ => none

/-- The bytes a data reader covers. -/
def readerBytes (r : Reader) : List UInt8 :=
  (r.data.data.toList.drop r.pos).take (r.stop - r.pos)

/-- A sequential file: page info, end of page, end of file (13-byte file header). -/
def seqFile : List UInt8 :=
  fhdr 0x01 ++ seg 0 48 1 pageData ++ seg 1 49 1 [] ++ seg 2 51 0 []

/-- File header tests (D.4). -/
def runHeader : IO Nat := do
  let mut f := 0
  let hd (l : List UInt8) := parseFileHeader Limits.default (Reader.ofByteArray (pack l) .file)
  let want1 : FileHeader := { organisation := .sequential, extTemplates := false, pageCount := some 5 }
  let want2 : FileHeader := { organisation := .randomAccess, extTemplates := true, pageCount := none }
  match hd (fhdr 0x01 5) with
  | .ok (h, r) =>
    f := f + (← expect "sequential, 5 pages"
      (h == want1 && r.pos == 13 && h.encodedSize == 13 && h.flags == 1))
  | .error _ => f := f + (← expect "header parses" false)
  match hd (fhdr 0x06) with
  | .ok (h, r) =>
    f := f + (← expect "random access, unknown pages, extended templates"
      (h == want2 && r.pos == 9 && h.encodedSize == 9 && h.flags == 6))
  | .error _ => f := f + (← expect "header 0x06 parses" false)
  for flags in [0:16] do
    let bytes := fhdr flags 5
    f := f + (← expect s!"all defined file flags {flags}" (match hd bytes with
      | .ok (h, r) => h.extTemplates == (flags / 4 % 2 == 1) && h.colour == (flags ≥ 8) &&
          r.atEnd && Encode.serialiseFileHeader h == bytes
      | .error _ => false))
  for b in [0x10, 0x20, 0x40, 0x80, 0xF1, 0x19] do
    f := f + (← expect s!"reserved bit {b} → malformed" (isErr (hd (fhdr b)) .malformed .file))
  f := f + (← expect "bad ID string → malformed"
    (isErr (hd ([0x97, 0x4A, 0x42, 0x32, 0x0D, 0x0A, 0x1A, 0x0B, 0x01] ++ be32 1))
      .malformed .file))
  f := f + (← expect "bad ID: error offset 0"
    ((err? (hd ([0x98] ++ (fhdr 0x03).drop 1))).map (·.offset) == some 0))
  f := f + (← expect "page count over maxPages → limitExceeded .pages"
    ((err? (parseFileHeader Limits.tight (Reader.ofByteArray (pack (fhdr 0x01 17)) .file))).map
      (·.kind) == some (.limitExceeded .pages)))
  f := f + (← expect "page count = maxPages accepted"
    (err? (parseFileHeader Limits.tight (Reader.ofByteArray (pack (fhdr 0x01 16)) .file))).isNone)
  for k in [0:13] do
    f := f + (← expect s!"header prefix {k} → truncated"
      (isErr (hd ((fhdr 0x01).take k)) .truncated .file))
  f := f + (← expect "startsWithFileId" (startsWithFileId (pack seqFile) &&
    !startsWithFileId (pack (seg 0 48 1 pageData)) && !startsWithFileId (pack (fileId.take 7))))
  return f

/-- Organisation tests (D.1–D.3). -/
def runOrganisations : IO Nat := do
  let mut f := 0
  -- sequential: data follows each header
  f := f + (← expect "sequential segments" (sums (pf seqFile) ==
    some [(0, 48, .main, 24, 19), (1, 49, .main, 54, 0), (2, 51, .main, 65, 0)]))
  -- sequential without end of file: stops at end of input
  let noEof := fhdr 0x03 ++ seg 0 48 1 pageData ++ seg 1 49 1 []
  f := f + (← expect "sequential without EOF" (sums (pf noEof) ==
    some [(0, 48, .main, 20, 19), (1, 49, .main, 50, 0)]))
  -- trailing bytes after end of file are counted, not parsed
  match pf (seqFile ++ [1, 2, 3]) with
  | .ok p => f := f + (← expect "trailing bytes" (p.trailing == 3 && p.segments.size == 3))
  | .error _ => f := f + (← expect "trailing bytes parse" false)
  match pf seqFile with
  | .ok p => f := f + (← expect "no trailing bytes" (p.trailing == 0 && p.header.isSome))
  | .error _ => f := f + (← expect "seqFile parses" false)
  -- random access: all headers (through end of file), then all data
  let ra := fhdr 0x00 ++ hdr 0 48 1 19 ++ hdr 1 38 1 5 ++ hdr 2 49 1 0 ++ hdr 3 51 0 0 ++
    pageData ++ [9, 9, 9, 9, 9]
  f := f + (← expect "random-access segments" (sums (pf ra) ==
    some [(0, 48, .main, 57, 19), (1, 38, .main, 76, 5), (2, 49, .main, 81, 0),
          (3, 51, .main, 81, 0)]))
  match pf ra with
  | .ok p =>
    f := f + (← expect "random-access header offsets"
      (p.segments.toList.map (·.headerStart) == [13, 24, 35, 46]))
    match p.segments[1]? with
    | some s =>
      match ({ main := pack ra } : Input).dataReader s with
      | .ok r => f := f + (← expect "data reader bytes" (readerBytes r == [9, 9, 9, 9, 9] &&
          r.stage == .segment))
      | .error _ => f := f + (← expect "data reader" false)
    | none => f := f + (← expect "segment 1 exists" false)
  | .error _ => f := f + (← expect "random access parses" false)
  -- random access with a data part too short
  f := f + (← expect "random access, data truncated"
    (isErr (pf (ra.take (ra.length - 1))) .truncated .file))
  -- embedded: globals first, marked; no file header
  let globals := seg 0 0 0 [1, 2, 3] ++ seg 1 53 0 [4, 5]
  let main := seg 2 48 1 pageData ++ seg 3 38 1 [6, 7, 8, 9]
  let inp : Input := { main := pack main, globals := pack globals }
  match parseEmbedded Limits.default inp with
  | .ok p =>
    f := f + (← expect "embedded segments" (p.segments.toList.map summary ==
      [(0, 0, .globals, 11, 3), (1, 53, .globals, 25, 2),
       (2, 48, .main, 11, 19), (3, 38, .main, 41, 4)] && p.header.isNone && p.trailing == 0))
    let bs := p.segments.toList.map fun s =>
      match inp.dataReader s with
      | .ok r => readerBytes r
      | .error _ => []
    f := f + (← expect "embedded data readers" (bs == [[1, 2, 3], [4, 5], pageData, [6, 7, 8, 9]]))
  | .error _ => f := f + (← expect "embedded parses" false)
  match parseEmbedded Limits.default { main := pack main } with
  | .ok p => f := f + (← expect "embedded without globals" (p.segments.size == 2))
  | .error _ => f := f + (← expect "embedded without globals parses" false)
  -- the segment limit counts globals and main together
  let L2 : Limits := { maxSegments := 3 }
  f := f + (← expect "embedded segment limit"
    ((err? (parseEmbedded L2 inp)).map (·.kind) == some (.limitExceeded .segments)))
  f := f + (← expect "sequential segment limit"
    ((err? (pf seqFile { maxSegments := 2 })).map (·.kind) == some (.limitExceeded .segments)))
  f := f + (← expect "sequential at the segment limit" ((err? (pf seqFile { maxSegments := 3 })).isNone))
  f := f + (← expect "random-access segment limit"
    ((err? (pf ra { maxSegments := 3 })).map (·.kind) == some (.limitExceeded .segments)))
  -- truncation: every prefix of the sequential file
  let bounds := [13, 24 + 19, 54, 65]
  for k in [0:seqFile.length] do
    let x := pf (seqFile.take k)
    if bounds.contains k then
      f := f + (← expect s!"prefix {k} at a segment boundary parses" (err? x).isNone)
    else
      f := f + (← expect s!"prefix {k} → truncated" (isErr x .truncated .file))
  -- every prefix of the embedded main stream
  for k in [1:main.length] do
    let x := parseEmbedded Limits.default { main := pack (main.take k) }
    if k != 30 then
      f := f + (← expect s!"embedded prefix {k} → truncated" (isErr x .truncated .file))
  return f

/-- A 17-byte region information field (contents irrelevant). -/
def regionInfo : List UInt8 := List.replicate 17 0

/-- Parse the segment range from the file, then check the production decoder and
specification against the same expected result, including absolute error offsets. -/
private def checkMmrSegment (file : List UInt8) (want : Except Error (RegionInfo × Spec.Bitmap)) :
    Bool := Id.run do
  let some s := (pf file).toOption.bind (·.segments[0]?) | return false
  let .ok r := ({ main := pack file } : Input).dataReader s | return false
  let unknown := s.header.dataLength.isNone
  match decodeGenericSegment Limits.default r unknown,
      Spec.decodeGenericSegment Limits.default r unknown, want with
  | .ok (ri, bm), .ok spec, .ok expected => (ri, bm.toSpec) == expected && spec == expected
  | .error e, .error se, .error expected => e == expected && se == expected
  | _, _, _ => false

/-- Without EOFB the black run ends in a zero byte, overlapping the 7.2.7 delimiter.
Check that the parser finds the next segment and the region decoder sees the whole row. -/
def runMmrDelimiter : IO Nat := do
  let mut f := 0
  let row := Spec.Bitmap.new 10 1 true
  let hd : GenericRegionHeader := ⟨⟨10, 1, 0, 0, .or⟩, ⟨true, 0, false, false⟩, []⟩
  let known := Encode.File.genericData hd row
  let data := Encode.File.genericData hd row true
  f := f + (← expect "known MMR omits EOFB" (known.drop 18 == [0x26, 0xA1, 0x00]))
  f := f + (← expect "unknown MMR includes EOFB, delimiter and row count"
    (data.drop 18 == [0x26, 0xA1, 0x00, 0x04, 0x00, 0x40, 0, 0] ++ be32 1))
  let file := fhdr 0x01 ++ hdr 0 38 1 0xFFFFFFFF ++ data ++ seg 1 51 0 []
  let parsed := pf file
  f := f + (← expect "unknown MMR length and following EOF"
    (sums parsed == some [(0, 38, .main, 24, 30), (1, 51, .main, 65, 0)]))
  f := f + (← expect "unknown MMR actual height and all ten black pixels"
    (checkMmrSegment file (.ok (hd.region, row))))
  let fixed := fhdr 0x01 ++ seg 0 38 1 known ++ seg 1 51 0 []
  f := f + (← expect "known MMR decodes without EOFB"
    (checkMmrSegment fixed (.ok (hd.region, row))))
  -- A white row ends in 80, so omission cannot overlap the delimiter as for the black row.
  -- The first coded byte is at 24 + 18. Each bad file still has a full row and row count.
  let whiteFile (body : List UInt8) :=
    fhdr 0x01 ++ hdr 0 38 1 0xFFFFFFFF ++ data.take 18 ++ body ++ [0, 0] ++ be32 1 ++
      seg 1 51 0 []
  f := f + (← expect "unknown MMR white row with EOFB"
    (checkMmrSegment (whiteFile [0x80, 8, 0, 0x80]) (.ok (hd.region, Spec.Bitmap.new 10 1 false))))
  f := f + (← expect "unknown MMR missing EOFB"
    (checkMmrSegment (whiteFile [0x80]) (.error (Error.truncated .mmr 42))))
  f := f + (← expect "unknown MMR short EOFB excludes delimiter bytes"
    (checkMmrSegment (whiteFile [0x80, 8]) (.error (Error.truncated .mmr 42))))
  f := f + (← expect "unknown MMR incorrect EOFB"
    (checkMmrSegment (whiteFile [0x80, 8, 1, 0x80]) (.error (Error.malformed .mmr 42 (a := 6)))))
  return f

/-- Unknown-length immediate generic regions (7.2.7). -/
def runUnknownLength : IO Nat := do
  let mut f := 0
  -- arithmetic, template 0: 8 AT bytes, one pair equal to FF AC (must be skipped)
  let at0 : List UInt8 := [0xFF, 0xAC, 0x03, 0xFF, 0xFE, 0xFE, 0xFE, 0xFE]
  let coded : List UInt8 := [0x12, 0xFF, 0x7F, 0x00, 0x00, 0x34]
  let d0 := regionInfo ++ [0x00] ++ at0 ++ coded ++ [0xFF, 0xAC] ++ be32 3
  let file0 := fhdr 0x01 ++ seg 0 48 1 pageData ++ hdr 1 38 1 0xFFFFFFFF ++ d0 ++
    seg 2 49 1 [] ++ seg 3 51 0 []
  f := f + (← expect "MQ, template 0, FF AC in AT bytes" (sums (pf file0) ==
    some [(0, 48, .main, 24, 19), (1, 38, .main, 54, d0.length), (2, 49, .main, 54 + d0.length + 11, 0),
          (3, 51, .main, 54 + d0.length + 22, 0)]))
  f := f + (← expect "d0 length" (d0.length == 17 + 1 + 8 + 6 + 2 + 4))
  -- MMR: no AT bytes; 00 00 ends it
  let d1 := regionInfo ++ [0x01] ++ [0xAA, 0xFF, 0xAC, 0x55] ++ [0x00, 0x00] ++ be32 9
  let file1 := fhdr 0x01 ++ hdr 0 38 1 0xFFFFFFFF ++ d1 ++ seg 1 51 0 []
  f := f + (← expect "MMR" (sums (pf file1) ==
    some [(0, 38, .main, 24, d1.length), (1, 51, .main, 24 + d1.length + 11, 0)]))
  -- template 1: 2 AT bytes (FF AC there is skipped)
  let d2 := regionInfo ++ [0x02] ++ [0xFF, 0xAC] ++ [0x01] ++ [0xFF, 0xAC] ++ be32 1
  f := f + (← expect "template 1" (sums (pf (fhdr 0x01 ++ hdr 0 38 1 0xFFFFFFFF ++ d2)) ==
    some [(0, 38, .main, 24, d2.length)]))
  -- extended template 0: 24 AT bytes
  let at24 : List UInt8 := (List.replicate 11 [0xFF, 0xAC]).flatten ++ [0x01, 0x02]
  let d3 := regionInfo ++ [0x10] ++ at24 ++ [0x00, 0x00] ++ [0xFF, 0xAC] ++ be32 2
  f := f + (← expect "extended template 0" (sums (pf (fhdr 0x05 ++ hdr 0 38 1 0xFFFFFFFF ++ d3)) ==
    some [(0, 38, .main, 24, d3.length)]))
  -- the marker must be followed by 4 bytes: a marker too close to the end is not taken
  let d4 := regionInfo ++ [0x00] ++ List.replicate 8 0 ++ [0xFF, 0xAC, 0, 0, 0]
  f := f + (← expect "marker without row count → truncated"
    (isErr (pf (fhdr 0x01 ++ hdr 0 38 1 0xFFFFFFFF ++ d4)) .truncated .file))
  f := f + (← expect "no marker → truncated"
    (isErr (pf (fhdr 0x01 ++ hdr 0 38 1 0xFFFFFFFF ++ regionInfo ++ [0x00] ++
      List.replicate 20 0x11)) .truncated .file))
  f := f + (← expect "missing flags byte → truncated"
    (isErr (pf (fhdr 0x01 ++ hdr 0 38 1 0xFFFFFFFF ++ regionInfo)) .truncated .file))
  -- random access with an unknown-length region
  let ra := fhdr 0x00 ++ hdr 0 38 1 0xFFFFFFFF ++ hdr 1 51 0 0 ++ d1
  f := f + (← expect "random access, unknown length" (sums (pf ra) ==
    some [(0, 38, .main, 35, d1.length), (1, 51, .main, 35 + d1.length, 0)]))
  -- unknown length on another type is rejected by the segment header parser
  f := f + (← expect "unknown length on type 36 → malformed"
    (isErr (pf (fhdr 0x01 ++ hdr 0 36 1 0xFFFFFFFF ++ d1)) .malformed .segment))
  return f

/-- Groups of the corpus whose `.jb2`/`.jbig2` files must all parse. -/
def corpusGroups : List String := ["jbig2dec", "artifex-tests", "serenity"]

/-- Files of those groups known not to parse (none so far). -/
def knownBad : List String := []

/-- Parses every `.jb2`/`.jbig2` file of `corpusGroups`; skips when `corpus/files` is
absent. -/
def runCorpus : IO Nat := do
  let root : System.FilePath := "corpus/files"
  if !(← root.pathExists) then
    IO.println "  file: corpus/files absent, corpus part skipped"
    return 0
  let mut f := 0
  let mut total := 0
  let mut okCount := 0
  let mut segTotal := 0
  let mut failures : Array String := #[]
  for g in corpusGroups do
    let dir := root / g
    if !(← dir.pathExists) then continue
    let files ← dir.walkDir
    let files := files.qsort (fun a b => a.toString < b.toString)
    for p in files do
      if p.extension != some "jb2" && p.extension != some "jbig2" then continue
      total := total + 1
      let d ← IO.FS.readBinFile p
      match parseFile Limits.default d with
      | .ok pf =>
        okCount := okCount + 1
        segTotal := segTotal + pf.segments.size
      | .error e =>
        failures := failures.push s!"{p} ({repr e.kind}, {repr e.stage}, offset {e.offset})"
        if !knownBad.any (p.toString.endsWith ·) then f := f + 1
  IO.println s!"  file: corpus {okCount}/{total} files parse ({segTotal} segments)"
  for x in failures do IO.println s!"    failed: {x}"
  -- hayro-jbig2's unknown-length streams
  let hayro := root / "hayro-jbig2" / "hayro-jbig2" / "tests" / "streams"
  if ← hayro.pathExists then
    for n in ["generic_unknown_length", "generic_unknown_length_mmr",
              "generic_unknown_length_custom_at"] do
      let p := hayro / (n ++ ".jbig2")
      if ← p.pathExists then
        let d ← IO.FS.readBinFile p
        match parseFile Limits.default d with
        | .ok pf =>
          let unk := pf.segments.toList.filter (·.header.dataLength.isNone)
          f := f + (← expect s!"hayro {n}: one unknown-length region, no trailing bytes"
            (unk.length == 1 && pf.trailing == 0))
        | .error e =>
          f := f + (← expect s!"hayro {n} parses ({repr e.kind} at {e.offset})" false)
    let p := hayro / "lenient_unknown_length_intermediate.jbig2"
    if ← p.pathExists then
      let d ← IO.FS.readBinFile p
      f := f + (← expect "hayro lenient_unknown_length_intermediate rejected"
        (isErr (parseFile Limits.default d) .malformed .segment))
  return f

-- A file declaration alone has no pixel semantics. Compare both decoders
-- to an independent one-pixel expectation or an exact diagnostic.
private def declarationCase (name : String) (bytes : ByteArray)
    (expected : Except Error Bool) : IO Nat := do
  let mut f := 0
  for opt in [DecodeOptions.strict, DecodeOptions.lenient] do
    let fast := (decodeFile Limits.default bytes opt).map (Array.map Page.toSpec)
    let spec := Spec.decodeFile Limits.default bytes opt
    for (api, result) in [("fast", fast), ("spec", spec)] do
      let ok := match expected, result with
        | .ok b, .ok ps => ps.size == 1 && (ps[0]?.map (·.bitmap.rows)) == some [[b]]
        | .error e, .error actual => e == actual
        | _, _ => false
      f := f + (← expect s!"{name}, {api}, lenient {opt.graph.deadRefs}" ok)
  return f

-- D.4.2 bits 2 and 3 are independent. Test declared and undeclared
-- extended coding, unused declarations and rejection of colour content.
private def runDeclarations : IO Nat := do
  let base := be32 1 ++ be32 1 ++ be32 0 ++ be32 0
  let page := base ++ [0x60,0,0]
  let info := seg 0 48 1 page
  let ends := seg 2 49 1 [] ++ seg 3 51 0 []
  let hd : GenericRegionHeader :=
    ⟨⟨1,1,0,0,.or⟩, ⟨false,0,false,true⟩, Spec.Generic.Template.nominalAT .ext⟩
  let data := Encode.File.genericData hd (.new 1 1 true)
  let mut f := 0
  for bits in [0,4,8,12] do
    let file := fun body => pack (fhdr (bits + 1) ++ body ++ ends)
    f := f + (← declarationCase s!"unused declarations {bits}" (file info) (.ok false))
    for kind in [36,38,39] do
      let seq := file (info ++ seg 1 kind 1 data)
      let ra := pack (fhdr bits ++ hdr 0 48 1 page.length ++ hdr 1 kind 1 data.length ++
        ends ++ page ++ data)
      f := f + (← declarationCase s!"extended sequential {bits} type {kind}" seq (.ok (kind != 36)))
      f := f + (← declarationCase s!"extended random {bits} type {kind}" ra (.ok (kind != 36)))
    f := f + (← declarationCase s!"transparent page {bits}"
      (file (seg 0 48 1 (base ++ [0x80,0,0]))) (.error (.unsupported .page 40 0x80)))
    -- Isolate the individual colour guards even with a contradictory bilevel page.
    f := f + (← declarationCase s!"coloured region {bits}"
      (file (info ++ seg 1 39 1 (base ++ [12]))) (.error (.unsupported .segment 70 12 4)))
    f := f + (← declarationCase s!"palette {bits}"
      (file (info ++ seg 1 54 1 [])) (.error (.unsupported .segment 43 54 1)))
  let embedded := pack (info ++ seg 1 39 1 data)
  for opt in [DecodeOptions.strict, DecodeOptions.lenient] do
    let fast := (decodeEmbedded Limits.default none embedded opt).map Page.toSpec
    let spec := Spec.decodeEmbedded Limits.default none embedded opt
    for result in [fast, spec] do
      f := f + (← expect "headerless extended" (match result with
        | .ok p => p.bitmap.rows == [[true]]
        | .error _ => false))
  -- Compare actual Annex K streams to copies with just the missing
  -- declaration restored. The first error must stay at the same byte.
  let root : System.FilePath := "corpus/files/t88-annex-k"
  if ← root.pathExists then
    for (name,flags,err) in [("codeStreamTest1_TT7", (5 : UInt8), Error.malformed .symbolDict 91 0 9),
        ("codeStreamTest3_TT8", 9, Error.unsupported .page 40 0x81)] do
      let bytes ← IO.FS.readBinFile (root / s!"{name}.jb2")
      f := f + (← expect s!"{name} original flags" (bytes[8]? == some 1))
      f := f + (← declarationCase name bytes (.error err))
      if h : 8 < bytes.size then
        f := f + (← declarationCase s!"{name} declared" (bytes.set 8 flags) (.error err))
  return f

/-- Runs every check of the suite; returns the number of failures. -/
def run : IO Nat := do
  let mut f := 0
  f := f + (← runHeader)
  f := f + (← runDeclarations)
  f := f + (← runOrganisations)
  f := f + (← runUnknownLength)
  f := f + (← runMmrDelimiter)
  f := f + (← runCorpus)
  return f

end JBIG2.Tests.File
