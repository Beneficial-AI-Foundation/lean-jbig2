import Lean.Data.Json
import JBIG2.Image
import Tests.Decode

/-!
# Tests: the consumer API (task 7.1; Plan.md §1, §9; `docs/api.md`)

1. **Hand-built embedded streams** (`embeddedChecks`; segments from `Tests.Decode`'s
   builders, no file header): one page without globals (a generic region; page number,
   dimensions, resolution, default pixel, `rows`); with a `/JBIG2Globals` stream (a global
   pattern dictionary, a halftone region in the image stream) decoded twice with the same
   globals; the globals missing → error; a stream with no page (`b = 1`), two pages (strict
   `b = 2`; `firstPage` and `lenient` → the first; `.only 2` → the second; `.only 5` →
   `b = 3`); a page number other than 1; an end-of-page and an end-of-file segment present
   anyway; a stream that wrongly starts with a file header (refused, 7.4 decides);
   `maxDecodedBytes` enforced. When `jbig2dec` is installed, the hand-built streams are
   also decoded by `jbig2dec -e` and compared byte for byte (PBM, padding = default pixel).
2. **The page layout and the PDF sample convention** (`layoutChecks`): `rows` has padding
   bits 0 for both default pixels; `toPdfSamples` is the inverted raster with padding 0,
   `toPdfSamples (decodeInverted := true)` = `rows`; bit-level checks against `Page.get`;
   `checkDims` (equal, width `b = 4`, height `b = 5`).
3. **Options** (`optionChecks`): the `lenient` preset's fields; `decodeFile` with page
   selection on a two-page file (`.only 2`, `.only 9` → `b = 3`); `strict = {}`.
4. **PDF corpus** (`corpusChecks`; skipped when `corpus/files/pdf_jbig2` is absent): the
   extracted streams `**/*.jb2e` with their JSON sidecars (globals paired through the
   sidecar's `globals.file`, never by name; Gotchas 0.8, 1.8). By default a fixed sample
   (`sample`); every stream with `JBIG2_CORPUS=1`. Each is decoded by `decodeEmbedded`
   (strict, then lenient when strict fails), its dimensions checked against the sidecar's
   `width`/`height` (`checkDims`), and its page compared with `jbig2dec -e [globals] stream`
   (when installed; probed once). Disagreements on `knownStreams` are reported, not failed
   (the triage is task 7.3/7.4).
-/

namespace JBIG2.Tests.Api

open JBIG2 JBIG2.Tests.Decode

/-- Runs one named check, printing a line on failure; returns 1 on failure, 0 on success. -/
def check (name : String) (ok : Bool) : IO Nat := do
  if ok then return 0
  IO.eprintln s!"  FAIL api: {name}"
  return 1

/-- An embedded stream: the segments (header then data), no file header. -/
def mkStream (segs : List (List UInt8 × List UInt8)) : ByteArray :=
  pack (segs.map fun (h, d) => h ++ d).flatten

/-- Whether `x` is the page `n` with pixels `exp` (`w × h`). -/
def pageIs (x : Except Error Page) (n w h : Nat) (exp : Nat → Nat → Bool) : Bool :=
  match x with
  | .ok p => p.number == n && hasPixels p.bitmap w h exp
  | .error _ => false

/-- Page information data with resolutions. -/
def pageInfoRes (w h xr yr : Nat) (defPix : Bool := false) : List UInt8 :=
  Encode.serialisePageInfo
    { width := w, height := h, xRes := xr, yRes := yr,
      flags := { lossless := true, refinements := false, defaultPixel := defPix,
                 defaultOp := .or, auxBuffers := false, opOverride := false },
      striped := false, maxStripe := 0 }

/-! ## jbig2dec -/

/-- Whether jbig2dec is installed (probed once with `--version`: a missing command may "run"
with a nonzero exit code instead of throwing). -/
def haveJbig2dec : IO Bool := do
  let probe ← (some <$> IO.Process.output { cmd := "jbig2dec", args := #["--version"] })
    <|> pure none
  return match probe with
    | some o => o.exitCode == 0
    | none => false

/-- `jbig2dec -e -t pbm -o out [globals] stream` (without `-e` when not `embedded`):
`some (output bytes)` when it decodes
(exit code 0, no "FATAL" on stderr, nonempty output), `none` otherwise. -/
def jbig2decEmbedded (globals : Option System.FilePath) (stream : System.FilePath)
    (embedded : Bool := true) : IO (Option ByteArray) := do
  let (h, tmp) ← IO.FS.createTempFile
  h.flush
  let files := match globals with
    | some g => #[g.toString, stream.toString]
    | none => #[stream.toString]
  let out ← (some <$> IO.Process.output
      { cmd := "jbig2dec",
        args := (if embedded then #["-e"] else #[]) ++ #["-t", "pbm", "-o", tmp.toString] ++
          files })
    <|> pure none
  let res ← match out with
    | some o =>
      let bytes ← IO.FS.readBinFile tmp
      if o.exitCode == 0 && (o.stderr.splitOn "FATAL").length == 1 && bytes.size > 0 then
        pure (some bytes)
      else pure none
    | none => pure none
  try IO.FS.removeFile tmp catch _ => pure ()
  return res

/-- jbig2dec's decode of in-memory streams (written to temporary files). -/
def jbig2decBytes (globals : Option ByteArray) (stream : ByteArray) : IO (Option ByteArray) := do
  let (hs, ps) ← IO.FS.createTempFile
  hs.write stream
  hs.flush
  let gp ← match globals with
    | some g => do
      let (hg, pg) ← IO.FS.createTempFile
      hg.write g
      hg.flush
      pure (some pg)
    | none => pure none
  let r ← jbig2decEmbedded gp ps
  try IO.FS.removeFile ps catch _ => pure ()
  if let some pg := gp then try IO.FS.removeFile pg catch _ => pure ()
  return r

/-- Compares our page of a hand-built stream with jbig2dec's (when `tool`). -/
def compareTool (tool : Bool) (name : String) (globals : Option ByteArray) (stream : ByteArray)
    (ours : Except Error Page) : IO Nat := do
  if !tool then return 0
  let ref ← jbig2decBytes globals stream
  match ours, ref with
  | .ok p, some out => check s!"{name}: = jbig2dec -e" (pbmPage p == out)
  | .ok _, none => check s!"{name}: jbig2dec -e decodes it" false
  | .error _, _ => return 0

/-! ## 1. Hand-built embedded streams -/

/-- Hand-built embedded streams (module doc, part 1). -/
def embeddedChecks (tool : Bool) : IO Nat := do
  let mut f := 0
  let L := Limits.default
  -- one page, no globals: 37 × 21 (odd width), resolution 300 dpi ≈ 11811 px/m
  let gen := seg 1 .immediateGeneric 1 (genericData 37 21 0 0 .or patA false)
  let s1 := mkStream [seg 0 .pageInfo 1 (pageInfoRes 37 21 11811 5906), gen]
  let r1 := decodeEmbedded L none s1
  f := f + (← check "one page, no globals" (pageIs r1 1 37 21 patA))
  f := f + (← check "dimensions, resolution, default pixel"
    (match r1 with
     | .ok p => p.width == 37 && p.height == 21 && p.stride == 5 && p.xRes == 11811 &&
         p.yRes == 5906 && !p.defaultPixel && p.rows.size == 5 * 21
     | .error _ => false))
  f := f + (← check "an empty globals stream = no globals"
    (pageIs (decodeEmbedded L (some ByteArray.empty) s1) 1 37 21 patA))
  f := f + (← compareTool tool "one page, no globals" none s1 r1)
  -- with globals: a global pattern dictionary (page 0, retained), a halftone region
  let pdG := pdHeader true 5 2 3
  let htG := htHeader .or false false false .or
  let valsG := htValues 9 7 3
  let regG := htRegion htG pdG valsG
  let globals := mkStream [seg 0 .patternDict 0 (pdData pdG) (retain := ret true false)]
  let s2 := mkStream [seg 1 .pageInfo 1 (pageInfo 40 30),
    seg 2 .immediateLosslessHalftone 1 (htData htG pdG valsG) (refs := [0])]
  let r2 := decodeEmbedded L (some globals) s2
  f := f + (← check "with globals (global pattern dictionary)" (pageIs r2 1 40 30 (htPage regG)))
  f := f + (← compareTool tool "with globals" (some globals) s2 r2)
  -- the same globals shared by a second image (a generic region and the halftone region)
  let s3 := mkStream [seg 1 .pageInfo 1 (pageInfo 40 30),
    seg 2 .immediateGeneric 1 (genericData 40 30 0 0 .or patB false),
    seg 3 .immediateLosslessHalftone 1 (htData htG pdG valsG) (refs := [0])]
  let r3 := decodeEmbedded L (some globals) s3
  f := f + (← check "globals shared by a second image"
    (pageIs r3 1 40 30 fun x y => patB x y || htPage regG x y))
  f := f + (← compareTool tool "globals shared" (some globals) s3 r3)
  f := f + (← check "globals missing → error" (!(decodeEmbedded L none s2).toBool))
  -- no page
  f := f + (← check "no page → malformed decode b = 1"
    (failsWith (decodeEmbedded L none ByteArray.empty) .malformed .decode (·.b == 1)))
  f := f + (← check "globals only, no page → b = 1"
    (failsWith (decodeEmbedded L (some globals) ByteArray.empty) .malformed .decode (·.b == 1)))
  -- two pages
  let two := mkStream [seg 0 .pageInfo 1 (pageInfo 37 21),
    seg 1 .immediateGeneric 1 (genericData 37 21 0 0 .or patA false),
    seg 2 .pageInfo 2 (pageInfo 16 8 true),
    seg 3 .immediateGeneric 2 (genericData 16 8 0 0 .or patB true)]
  f := f + (← check "two pages, strict → malformed decode a = 2, b = 2"
    (failsWith (decodeEmbedded L none two) .malformed .decode (fun e => e.a == 2 && e.b == 2)))
  f := f + (← check "two pages, firstPage → the first"
    (pageIs (decodeEmbedded L none two { firstPage := true }) 1 37 21 patA))
  f := f + (← check "two pages, lenient → the first"
    (pageIs (decodeEmbedded L none two .lenient) 1 37 21 patA))
  f := f + (← check "two pages, .only 2 → the second (default pixel 1 under an OR region)"
    (match decodeEmbedded L none two { pages := .only 2 } with
     | .ok p => p.number == 2 && p.defaultPixel && hasPixels p.bitmap 16 8 fun _ _ => true
     | .error _ => false))
  f := f + (← check ".only 5 → malformed decode a = 5, b = 3"
    (failsWith (decodeEmbedded L none two { pages := .only 5 }) .malformed .decode
      (fun e => e.a == 5 && e.b == 3)))
  -- page number 2 alone: accepted (PDF: "should be 1")
  let p2 := mkStream [seg 0 .pageInfo 2 (pageInfo 37 21),
    seg 1 .immediateGeneric 2 (genericData 37 21 0 0 .or patA false)]
  f := f + (← check "page number 2 accepted" (pageIs (decodeEmbedded L none p2) 2 37 21 patA))
  -- end of page and end of file present anyway
  let eop := mkStream [seg 0 .pageInfo 1 (pageInfo 37 21), gen, seg 2 .endOfPage 1 [],
    seg 3 .endOfFile 0 []]
  let re := decodeEmbedded L none eop
  f := f + (← check "end of page and end of file present: accepted" (pageIs re 1 37 21 patA))
  f := f + (← compareTool tool "end of page and end of file" none eop re)
  -- a file header in front (the pdf.js `jbig2_file_header` case): refused (7.4 decides)
  let withHeader := mkFile [seg 0 .pageInfo 1 (pageInfo 37 21), gen, seg 2 .endOfPage 1 []] 1
  f := f + (← check "a file header in an embedded stream: refused"
    (!(decodeEmbedded L none withHeader).toBool))
  f := f + (← check "the same bytes as a file: decoded"
    (onePageIs (decodeFile L withHeader) 37 21 patA))
  -- limits
  f := f + (← check "maxDecodedBytes enforced"
    (failsWith (decodeEmbedded { maxDecodedBytes := 5 * 21 - 1 } none s1)
      (.limitExceeded .decodedBytes) .page))
  f := f + (← check "maxDecodedBytes = page size: decoded"
    ((decodeEmbedded { maxDecodedBytes := 5 * 21 } none s1).toBool))
  -- a skipped page is not decoded: a broken second page does not stop `.only 1`
  let broken := mkStream [seg 0 .pageInfo 1 (pageInfo 37 21), gen,
    seg 2 .pageInfo 2 (pageInfo 16 8), seg 3 .immediateGeneric 2 [0, 1, 2]]
  f := f + (← check "a broken skipped page does not stop .only 1"
    (pageIs (decodeEmbedded L none broken { pages := .only 1 }) 1 37 21 patA))
  f := f + (← check "the broken page itself fails"
    (!(decodeEmbedded L none broken { pages := .only 2 }).toBool))
  return f

/-! ## 2. Layout and the PDF sample convention -/

/-- The bit of a packed raster `d` (stride `s`) at `(x, y)`, MSB first. -/
def bitOf (d : ByteArray) (s x y : Nat) : Bool :=
  Bitmap.bitAt (d[y * s + x / 8]?.getD 0) (x % 8)

/-- Whether every padding bit of the raster `d` (`w × h`, stride `s`) is 0. -/
def paddingZero (d : ByteArray) (w h : Nat) : Bool :=
  let s := Bitmap.strideOf w
  (List.range h).all fun y => (List.range (s * 8 - w)).all fun k => !bitOf d s (w + k) y

/-- Layout and sample-convention checks of one page. -/
def pageLayout (name : String) (p : Page) : IO Nat := do
  let mut f := 0
  let s := p.stride
  let w := p.width
  let h := p.height
  let pix := (List.range h).all fun y => (List.range w).all fun x =>
    bitOf p.rows s x y == p.get x y &&
    bitOf p.toPdfSamples s x y == !p.get x y &&
    bitOf (p.toPdfSamples (decodeInverted := true)) s x y == p.get x y
  f := f + (← check s!"{name}: rows / toPdfSamples bits" pix)
  f := f + (← check s!"{name}: sizes"
    (p.rows.size == s * h && p.toPdfSamples.size == s * h))
  f := f + (← check s!"{name}: padding bits 0"
    (paddingZero p.rows w h && paddingZero p.toPdfSamples w h))
  f := f + (← check s!"{name}: /Decode [1 0] = rows"
    (p.toPdfSamples (decodeInverted := true) == p.rows))
  f := f + (← check s!"{name}: checkDims"
    ((p.checkDims w h).toBool &&
     failsWith (p.checkDims (w + 1) h) .malformed .decode (fun e => e.a == w && e.b == 4) &&
     failsWith (p.checkDims w (h + 3)) .malformed .decode (fun e => e.a == h && e.b == 5)))
  return f

/-- Layout checks (module doc, part 2). -/
def layoutChecks : IO Nat := do
  let mut f := 0
  let L := Limits.default
  -- default pixel 0 and 1 (the padding bits of the buffer then hold 1s), odd widths
  for (w, dp) in ([(37, false), (37, true), (16, false), (9, true), (1, false)] :
      List (Nat × Bool)) do
    let s := mkStream [seg 0 .pageInfo 1 (pageInfo w 13 dp),
      seg 1 .immediateGeneric 1 (genericData w 7 0 3 .or patA false)]
    match decodeEmbedded L none s with
    | .ok p => f := f + (← pageLayout s!"{w} wide, default pixel {dp}" p)
    | .error e => f := f + (← check s!"{w} wide, default pixel {dp}: decodes ({errorLine e})" false)
  -- a known small raster: 10 × 2, row 0 = 1100000001, row 1 = 0, default pixel 0
  let s := mkStream [seg 0 .pageInfo 1 (pageInfo 10 2),
    seg 1 .immediateGeneric 1 (genericData 10 1 0 0 .or (fun x _ => x < 2 || x == 9) false)]
  f := f + (← check "10 × 2 raster bytes"
    (match decodeEmbedded L none s with
     | .ok p => p.rows.toList == [0xC0, 0x40, 0, 0] &&
         p.toPdfSamples.toList == [0x3F, 0x80, 0xFF, 0xC0]
     | .error _ => false))
  return f

/-! ## 3. Options -/

/-- Option checks (module doc, part 3). -/
def optionChecks : IO Nat := do
  let mut f := 0
  let o := DecodeOptions.lenient
  f := f + (← check "lenient preset" (o.graph.deadRefs && o.graph.eofPage && o.lenientOp &&
    o.lenientRefine && o.firstPage && o.pages == .all))
  let st := DecodeOptions.strict
  f := f + (← check "strict preset = defaults" (!st.graph.deadRefs && st.graph.eofPage &&
    !st.lenientOp && !st.lenientRefine && !st.firstPage && st.pages == .all))
  let two := mkFile [seg 0 .pageInfo 1 (pageInfo 37 21),
    seg 1 .immediateGeneric 1 (genericData 37 21 0 0 .or patA false),
    seg 2 .endOfPage 1 [], seg 3 .pageInfo 2 (pageInfo 16 8),
    seg 4 .immediateGeneric 2 (genericData 16 8 0 0 .or patB false),
    seg 5 .endOfPage 2 [], seg 6 .endOfFile 0 []] 2
  f := f + (← check "decodeFile: all pages" ((decodeFile Limits.default two).toOption.map
    (·.size) == some 2))
  f := f + (← check "decodeFile .only 2"
    (match decodeFile Limits.default two { pages := .only 2 } with
     | .ok ps => ps.size == 1 && ps.all fun p => p.number == 2 && hasPixels p.bitmap 16 8 patB
     | .error _ => false))
  f := f + (← check "decodeFile .only 9 → malformed decode b = 3"
    (failsWith (decodeFile Limits.default two { pages := .only 9 }) .malformed .decode
      (fun e => e.a == 9 && e.b == 3)))
  f := f + (← check "decodeFile .only 1: page 2 not counted against maxDecodedBytes"
    ((decodeFile { maxDecodedBytes := 5 * 21 } two { pages := .only 1 }).toBool &&
     !(decodeFile { maxDecodedBytes := 5 * 21 } two).toBool))
  return f

/-! ## 4. PDF corpus -/

/-- The default sample (file name relative to `corpus/files/pdf_jbig2/extracted`): streams
with globals (symbol dictionaries; one an `/ImageMask`) and without (generic, text,
halftone, another `/ImageMask`), one that jbig2dec 0.20 decodes wrongly (checked through an
equivalent stream) and one that only the lenient options decode (`deadRefs`). -/
def sample : List String :=
  [ "serenity/Tests/LibPDF/jbig2-globals/obj6.jb2e",
    "pdfminer/samples/contrib/pdf-with-jbig2/obj6.jb2e",
    "artifex-tests/Ghent_V5.0/GWG173_JBIG2_compression_X4/obj20.jb2e",
    "pdfium_tests/pdfium/bug_880920/obj9.jb2e",
    "pdf.js/test/pdfs/bitmap-halftone/obj5.jb2e",
    "pdf.js/test/pdfs/issue3371/obj13.jb2e",
    "pdf.js/test/pdfs/bitmap-symbol-context-reuse/obj5.jb2e",
    "pdf.js/test/pdfs/issue17871_top_right/obj5.jb2e" ]

/-- Streams on which a disagreement is known (reported, not failed): path suffix and
reason. The triage of the whole corpus is task 7.3/7.4. -/
def knownStreams : List (String × String) :=
  [ ("pdf.js/jbig2_file_header/", "the stream starts with a JBIG2 file header (7.4)"),
    ("bug_674771/", "page 3562×851, image dictionary 400×400 (Gotchas 0.8)"),
    ("bug_867501/", "wrong /Length: the stream is cut (Gotchas 0.8)") ]

/-- The SerenityOS stream directory (the pdf.js `bitmap-*.pdf` wrap these streams). -/
def serenityDir : System.FilePath := "corpus/files/serenity/Tests/LibGfx/test-inputs/jbig2"

/-- Extra equivalent streams for PDF streams that jbig2dec 0.20 decodes wrongly or not at all
(path suffix, stream in `serenityDir` coding the same page). -/
def extraEquivalents : List (String × String) :=
  [("pdf.js/test/pdfs/issue20439/", "bitmap.jbig2")]

/-- A stream coding the same page as the PDF stream `name` that jbig2dec decodes correctly,
for streams on which jbig2dec 0.20 has a known gap: for pdf.js `bitmap-X/obj5.jb2e` (a wrap
of SerenityOS's `bitmap-X.jbig2`), the equivalent stream that `Tests.Decode.knownDeviations`
records for `bitmap-X.jbig2`; else `extraEquivalents`. -/
def equivalentOf (name : String) : Option System.FilePath :=
  let pre := "pdf.js/test/pdfs/"
  let viaKnown : Option System.FilePath :=
    if name.startsWith pre then
      let base := ((name.drop pre.length).toString.splitOn "/").headD ""
      match knownDeviations.find? (·.1 == base ++ ".jbig2") with
      | some (_, _, some other) => some (serenityDir / other)
      | _ => none
    else none
  viaKnown <|> (extraEquivalents.find? fun (k, _) => (name.splitOn k).length > 1).map
    fun (_, o) => serenityDir / o

/-- A natural number field of a JSON object. -/
def jsonNat (j : Lean.Json) (k : String) : Option Nat :=
  (j.getObjValAs? Nat k).toOption

/-- The PDF corpus part (module doc, part 4). -/
def corpusChecks (tool : Bool) : IO Nat := do
  let root : System.FilePath := "corpus/files/pdf_jbig2/extracted"
  if !(← root.pathExists) then
    IO.println "  api: corpus/files/pdf_jbig2 absent, corpus part skipped"
    return 0
  let all := (← IO.getEnv "JBIG2_CORPUS") == some "1"
  let files ← root.walkDir
  let files := (files.filter (·.extension == some "jb2e")).qsort (·.toString < ·.toString)
  let files := if all then files
    else files.filter fun p => sample.any fun s => p.toString.endsWith s
  let mut f := 0
  let mut n := 0
  let mut nStrict := 0
  let mut nLenient := 0
  let mut nDims := 0
  let mut nCompared := 0
  let mut nSame := 0
  let mut nRefFails := 0
  let mut nEquiv := 0
  let mut nGlobals := 0
  for p in files do
    n := n + 1
    let name := (p.toString.drop (root.toString.length + 1)).toString
    let known := knownStreams.find? fun (k, _) => (name.splitOn k).length > 1
    let fail (why : String) : IO Nat := do
      match known with
      | some (_, r) =>
        IO.println s!"    known: {name}: {why} ({r})"
        return 0
      | none =>
        IO.eprintln s!"  FAIL api corpus: {name}: {why}"
        return 1
    let side := p.withExtension "json"
    let some j := (Lean.Json.parse (← IO.FS.readFile side)).toOption
      | f := f + (← fail "no JSON sidecar"); continue
    let gfile := match j.getObjVal? "globals" with
      | .ok g => (g.getObjValAs? String "file").toOption.map fun s => p.withFileName s
      | .error _ => none
    if gfile.isSome then nGlobals := nGlobals + 1
    let data ← IO.FS.readBinFile p
    let globals ← match gfile with
      | some g => some <$> IO.FS.readBinFile g
      | none => pure none
    let strict := decodeEmbedded Limits.default globals data
    let ours : Except Error Page := match strict with
      | .ok pg => .ok pg
      | .error _ => decodeEmbedded Limits.default globals data .lenient
    if strict.toBool then nStrict := nStrict + 1
    else if ours.toBool then
      nLenient := nLenient + 1
      if let .error e := strict then
        IO.println s!"    {name}: strict fails ({errorLine e}), lenient decodes"
    match ours with
    | .ok pg =>
      match jsonNat j "width", jsonNat j "height" with
      | some w, some h =>
        if (pg.checkDims w h).toBool then nDims := nDims + 1
        else f := f + (← fail s!"page {pg.width}×{pg.height}, dictionary {w}×{h}")
      | _, _ => f := f + (← fail "sidecar without width/height")
    | .error e => IO.println s!"    {name}: we fail ({errorLine e})"
    if tool then
      let ref ← jbig2decEmbedded gfile p
      nCompared := nCompared + 1
      -- jbig2dec's page of an equivalent stream, for its known gaps
      let viaEquivalent (pg : Page) (why : String) : IO (Option Bool) := do
        match equivalentOf name with
        | none => return none
        | some other =>
          let r ← jbig2decEmbedded none other (embedded := false)
          let ok := r == some (pbmPage pg)
          if ok then
            IO.println s!"    {name}: {why}; our page = jbig2dec's {other.fileName.getD ""}"
          return some ok
      match ours, ref with
      | .ok pg, some out =>
        if pbmPage pg == out then nSame := nSame + 1
        else
          let why := s!"page differs from jbig2dec -e ({pg.width}×{pg.height})"
          match ← viaEquivalent pg why with
          | some true => nEquiv := nEquiv + 1
          | some false => f := f + (← fail s!"{why}, and from jbig2dec's equivalent stream")
          | none => f := f + (← fail why)
      | .ok pg, none =>
        match ← viaEquivalent pg "jbig2dec -e fails" with
        | some true => nEquiv := nEquiv + 1
        | some false => f := f + (← fail "jbig2dec -e fails; page ≠ jbig2dec's equivalent stream")
        | none =>
          nRefFails := nRefFails + 1
          IO.println s!"    {name}: we decode, jbig2dec -e fails (no equivalent stream)"
      | .error e, some _ => f := f + (← fail s!"we fail ({errorLine e}), jbig2dec -e decodes")
      | .error _, none =>
        nSame := nSame + 1
        IO.println s!"    {name}: both fail"
  IO.println s!"  api: pdf_jbig2 {if all then "all" else "sample"}: {n} streams ({nGlobals} \
    with globals), {nStrict} decoded strict, {nLenient} lenient only, {nDims} dims = \
    sidecar, {nCompared} compared with jbig2dec -e, {nSame} agree (identical or both fail), \
    {nEquiv} = jbig2dec's page of an equivalent stream (its known gaps), {nRefFails} only \
    jbig2dec fails"
  if !tool then IO.println "  api: jbig2dec not installed, comparison skipped"
  return f

/-! ## Suite -/

/-- Runs every check; returns the number of failures. -/
def run : IO Nat := do
  let tool ← haveJbig2dec
  let mut f := 0
  f := f + (← embeddedChecks tool)
  f := f + (← layoutChecks)
  f := f + (← optionChecks)
  f := f + (← corpusChecks tool)
  return f

end JBIG2.Tests.Api
