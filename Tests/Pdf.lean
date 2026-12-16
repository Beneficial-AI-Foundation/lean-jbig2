import Lean.Data.Json
import Tests.Api

/-!
# Tests: the PDF corpus differential (task 7.3; Plan.md §8.4, §9; ISO 32000-1 §7.4.7; milestone M7)

Every extracted `pdf_jbig2` stream (`corpus/files/pdf_jbig2/extracted/**/*.jb2e`, task 0.8)
through `JBIG2.decodeEmbedded`, inside Lean — the in-process counterpart of
`scripts/diff-pdf-streams.py`, which also runs the second oracle on every stream and is the
classifier of record for M7. Skipped when `corpus/files/pdf_jbig2` is absent. By default a
fixed sample (`sample`, a superset of `Tests.Api.sample`); every stream with
`JBIG2_CORPUS=1`.

For each stream (its globals paired through the JSON sidecar's `globals.file`, never by
name; Gotchas 0.8):

1. `decodeEmbedded` with the strict options, then with `DecodeOptions.lenient` when strict
   refuses it;
2. the page's dimensions against the sidecar's `/Width` and `/Height` (`Page.checkDims`);
3. when `jbig2dec` is installed, the page against `jbig2dec -e [globals] stream` byte for byte
   (PBM, padding bits = the page's default pixel: `Tests.Decode.pbmPage`);
4. when poppler's `pdfimages` is installed and `JBIG2_POPPLER` is not `0`, the page against
   poppler's (`scripts/decode-ref.py --oracle poppler`, the stream wrapped into a PDF;
   padding bits cleared on both sides: SHA-1 of `Page.rows`). Poppler is no oracle on MMR
   generic regions, refinement regions, halftones and the extended template (task 0.7), so
   its disagreements are counted and listed here, not failed; `diff-pdf-streams.py` judges
   them.

Each stream lands in one class (as in `diff-pdf-streams.py`): identical to jbig2dec (and to
poppler, or not); a recorded deviation (`knownPdf`: an expected refusal, an expected
dimension mismatch, or an equivalent stream whose jbig2dec page ours must equal —
`Tests.Api.equivalentOf` for jbig2dec's known gaps on the pdf.js wraps of SerenityOS's
streams); decoded only by the lenient options (`lenientPdf`); otherwise a failure.
-/

namespace JBIG2.Tests.Pdf

open JBIG2 JBIG2.Tests.Decode JBIG2.Tests.Api

/-- The default sample (paths relative to `corpus/files/pdf_jbig2/extracted`):
`Tests.Api.sample` plus a stream refused by us and by jbig2dec 0.20 (042_13), one jbig2dec
cannot decode (an intermediate generic region), one on which poppler is wrong (MMR generic
region), the stream with a file header and the one whose dictionary has the wrong size. -/
def sample : List String :=
  Api.sample ++
  [ "artifex-tests/pdf/Jbig2_042_13/obj6.jb2e",
    "artifex-tests/pdf/Jbig2_042_03/obj6.jb2e",
    "pdf.js/test/pdfs/bitmap-refine/obj5.jb2e",
    "pdf.js/test/pdfs/jbig2_file_header/obj4.jb2e",
    "pdfium/testing/resources/bug_674771/obj5.jb2e" ]

/-- What a recorded deviation expects of our decoder. -/
inductive Expect where
  /-- Strict and lenient options both refuse the stream. -/
  | refuse
  /-- Our page equals jbig2dec's and has this size, which differs from the dictionary's. -/
  | dims (w h : Nat)
  /-- Our page equals jbig2dec's page of this file-format stream (under `corpus/files`). -/
  | equiv (path : System.FilePath)

/-- Recorded deviations (path substring, reason, expectation); the same list as
`KNOWN_PDF` of `scripts/diff-pdf-streams.py`. Streams not listed here whose pdf.js wrap
of a SerenityOS stream jbig2dec decodes wrongly use `Tests.Api.equivalentOf`. -/
def knownPdf : List (String × String × Expect) :=
  [ ("pdf.js/test/pdfs/jbig2_file_header/",
      "the embedded stream starts with a JBIG2 file header; jbig2dec -e refuses it too (7.4)",
      .refuse),
    ("pdfium/testing/resources/pixel/bug_867501/",
      "wrong /Length: the stream is cut (Gotchas 0.8)", .refuse),
    ("pdfium/testing/resources/bug_674771/",
      "/Width /Height 400×400, page information 3562×851 (Gotchas 0.8)", .dims 3562 851),
    ("artifex-tests/pdf/Jbig2_042_13/",
      "refused by us and by jbig2dec 0.20 (FATAL, published checksum = white page), poppler: \
      white page; as 042_13.jb2 (Tests.AnnexH refDeviations); reject draft coding", .refuse),
    ("artifex-tests/pdf/Jbig2_042_14/",
      "refused by us and by jbig2dec 0.20 (FATAL, white page), poppler: white page; as \
      042_14.jb2 (Tests.AnnexH refDeviations); reject draft coding", .refuse) ]

/-- Streams that only `DecodeOptions.lenient` decodes (path substring, reason). -/
def lenientPdf : List (String × String) :=
  [ ("pdf.js/test/pdfs/issue17871_top_right/", "dead reference (Gotchas 1.6)"),
    ("pdf.js/test/pdfs/issue17871_bottom_right/", "dead reference (Gotchas 1.6)") ]

/-- The first entry of `l` whose key occurs in `name`. -/
def lookup {α : Type} (l : List (String × α)) (name : String) : Option α :=
  (l.find? fun (k, _) => (name.splitOn k).length > 1).map (·.2)

/-- Whether poppler's `pdfimages` is installed (probed once with `-v`). -/
def havePdfimages : IO Bool := do
  let probe ← (some <$> IO.Process.output { cmd := "pdfimages", args := #["-v"] }) <|> pure none
  return match probe with
    | some o => o.exitCode == 0
    | none => false

/-- Poppler's page of an embedded stream through `scripts/decode-ref.py --oracle poppler`:
`some hash` (SHA-1 of the raster with padding bits cleared) when it decodes, `none` when it
fails. -/
def popplerHash (globals : Option System.FilePath) (stream : System.FilePath) :
    IO (Option String) := do
  let g := match globals with
    | some g => #["--globals", g.toString]
    | none => #[]
  let out ← (some <$> IO.Process.output
      { cmd := "python3",
        args := #["-I", "scripts/decode-ref.py", "--oracle", "poppler", "--json", "-", "-e",
          stream.toString] ++ g })
    <|> pure none
  let some o := out | return none
  let some j := (Lean.Json.parse o.stdout).toOption | return none
  let r := (j.getObjVal? "oracles").toOption.bind fun x => (x.getObjVal? "poppler").toOption
  let some r := r | return none
  if (r.getObjValAs? String "status").toOption != some "ok" then return none
  return (r.getObjValAs? String "hash").toOption

/-- The classes of `diff-pdf-streams.py` (module doc). -/
inductive Cls where
  /-- Identical to jbig2dec and to poppler. -/
  | both
  /-- Identical to jbig2dec; poppler differs, fails or is not run. -/
  | jbig2dec
  /-- A recorded deviation, its expectation met. -/
  | known
  /-- Strict refuses, lenient decodes to jbig2dec's page (`lenientPdf`). -/
  | lenient
  /-- Decoded, dimensions as the dictionary, jbig2dec not installed. -/
  | unchecked
  /-- Anything else: a failure. -/
  | unexplained
  deriving BEq

/-- Counters of the run. -/
structure Counts where
  /-- Streams per class, in the order of `Cls`. -/
  cls : Array Nat := #[0, 0, 0, 0, 0, 0]
  /-- Poppler's page = ours. -/
  popSame : Nat := 0
  /-- Poppler decodes another page. -/
  popDiff : Nat := 0
  /-- Poppler fails. -/
  popFail : Nat := 0

/-- The index of a class in `Counts.cls`. -/
def Cls.idx : Cls → Nat
  | .both => 0 | .jbig2dec => 1 | .known => 2 | .lenient => 3 | .unchecked => 4
  | .unexplained => 5

/-- Classifies one stream (module doc); returns the class and a message. -/
def classify (tool : Bool) (name : String) (p : System.FilePath)
    (gfile : Option System.FilePath) (w h : Nat) (strictErr : Option Error)
    (ours : Except Error Page) (pop : Option (Option String)) : IO (Cls × String) := do
  let lenientOnly := strictErr.isSome && ours.toBool
  let dimsOk := match ours with
    | .ok pg => (pg.checkDims w h).toBool
    | .error _ => false
  let ref ← if tool then jbig2decEmbedded gfile p else pure none
  let sameJb := match ours, ref with
    | .ok pg, some out => pbmPage pg == out
    | _, _ => false
  let popNote := match pop, ours with
    | none, _ => "poppler not run"
    | some none, _ => "poppler fails"
    | some (some hp), .ok pg => if sha1 pg.rows == hp then "= poppler" else "poppler differs"
    | some (some _), .error _ => "poppler decodes"
  let strictNote := match strictErr with
    | some e => s!"; strict refuses ({errorLine e})"
    | none => ""
  if !tool then
    if lenientOnly && (lookup lenientPdf name).isNone then
      return (.unexplained, s!"lenient only, not on lenientPdf{strictNote}")
    if dimsOk then return (.unchecked, "jbig2dec not installed")
  if ours.toBool && sameJb && dimsOk then
    if lenientOnly then
      return match lookup lenientPdf name with
        | some r => (.lenient, s!"lenient = jbig2dec, {popNote} -- {r}{strictNote}")
        | none => (.unexplained, s!"lenient = jbig2dec but not on lenientPdf{strictNote}")
    return (if popNote == "= poppler" then .both else .jbig2dec, s!"= jbig2dec, {popNote}")
  let why := match ours with
    | .error e => s!"we refuse ({errorLine e})"
    | .ok pg =>
      if !sameJb then
        s!"page {pg.width}×{pg.height} " ++
          (if ref.isSome then "differs from jbig2dec -e" else "(jbig2dec -e fails)")
      else s!"page {pg.width}×{pg.height} = jbig2dec, dictionary {w}×{h}"
  let why := s!"{why}, {popNote}{if ours.toBool then strictNote else ""}"
  let viaEquiv (other : System.FilePath) (reason : String) : IO (Cls × String) := do
    match ours with
    | .ok pg =>
      let r ← jbig2decEmbedded none other (embedded := false)
      if dimsOk && r == some (pbmPage pg) &&
          (!lenientOnly || (lookup lenientPdf name).isSome) then
        return (.known, s!"{why} -- {reason}; our page = jbig2dec's {other.fileName.getD ""}")
      return (.unexplained, s!"{why} -- {reason}, but our page ≠ jbig2dec's \
        {other.fileName.getD ""}")
    | .error _ => return (.unexplained, s!"{why} -- {reason}, expected a decode")
  match lookup knownPdf name with
  | some (r, .refuse) =>
    return if ours.toBool then (.unexplained, s!"{why} -- expected a refusal ({r})")
      else (.known, s!"{why} -- {r}")
  | some (r, .dims dw dh) =>
    return match ours with
      | .ok pg =>
        if sameJb && pg.width == dw && pg.height == dh then (.known, s!"{why} -- {r}")
        else (.unexplained, s!"{why} -- expected {dw}×{dh} = jbig2dec ({r})")
      | .error _ => (.unexplained, s!"{why} -- expected a decode ({r})")
  | some (r, .equiv other) => viaEquiv other r
  | none =>
    match equivalentOf name with
    | some other => viaEquiv other "a known jbig2dec 0.20 gap (Tests.Decode.knownDeviations)"
    | none => return (.unexplained, why)

/-- The PDF corpus differential (module doc). -/
def corpusChecks (tool : Bool) : IO Nat := do
  let root : System.FilePath := "corpus/files/pdf_jbig2/extracted"
  if !(← root.pathExists) then
    IO.println "  pdf: corpus/files/pdf_jbig2 absent, skipped"
    return 0
  let all := (← IO.getEnv "JBIG2_CORPUS") == some "1"
  let usePoppler := (← IO.getEnv "JBIG2_POPPLER") != some "0" && (← havePdfimages)
  let files ← root.walkDir
  let files := (files.filter (·.extension == some "jb2e")).qsort (·.toString < ·.toString)
  let files := if all then files
    else files.filter fun p => sample.any fun s => p.toString.endsWith s
  let mut f := 0
  let mut c : Counts := {}
  let mut nGlobals := 0
  for p in files do
    let name := (p.toString.drop (root.toString.length + 1)).toString
    let some j := (Lean.Json.parse (← IO.FS.readFile (p.withExtension "json"))).toOption
      | IO.eprintln s!"  FAIL pdf: {name}: no JSON sidecar"; f := f + 1; continue
    let gfile := match j.getObjVal? "globals" with
      | .ok g => (g.getObjValAs? String "file").toOption.map fun s => p.withFileName s
      | .error _ => none
    if gfile.isSome then nGlobals := nGlobals + 1
    let some w := jsonNat j "width"
      | IO.eprintln s!"  FAIL pdf: {name}: sidecar without width"; f := f + 1; continue
    let some h := jsonNat j "height"
      | IO.eprintln s!"  FAIL pdf: {name}: sidecar without height"; f := f + 1; continue
    let data ← IO.FS.readBinFile p
    let globals ← match gfile with
      | some g => some <$> IO.FS.readBinFile g
      | none => pure none
    let strict := decodeEmbedded Limits.default globals data
    let (strictErr, ours) : Option Error × Except Error Page := match strict with
      | .ok pg => (none, .ok pg)
      | .error e => (some e, decodeEmbedded Limits.default globals data .lenient)
    let pop ← if usePoppler then some <$> popplerHash gfile p else pure none
    match pop, ours with
    | some none, _ => c := { c with popFail := c.popFail + 1 }
    | some (some hp), .ok pg =>
      if sha1 pg.rows == hp then c := { c with popSame := c.popSame + 1 }
      else c := { c with popDiff := c.popDiff + 1 }
    | some (some _), .error _ => c := { c with popDiff := c.popDiff + 1 }
    | none, _ => pure ()
    let (k, msg) ← classify tool name p gfile w h strictErr ours pop
    c := { c with cls := c.cls.modify k.idx (· + 1) }
    if k == Cls.unexplained then
      IO.eprintln s!"  FAIL pdf: {name}: {msg}"
      f := f + 1
    else if k != Cls.both && k != Cls.unchecked then
      IO.println s!"    {name}: {msg}"
  let n (k : Cls) : Nat := c.cls[k.idx]?.getD 0
  IO.println s!"  pdf: pdf_jbig2 {if all then "all" else "sample"}: {files.size} streams \
    ({nGlobals} with globals): {n .both} identical to jbig2dec and poppler, {n .jbig2dec} \
    identical to jbig2dec only, {n .known} known deviations, {n .lenient} lenient only, \
    {n .unchecked} unchecked (no jbig2dec), {n .unexplained} unexplained"
  if usePoppler then
    IO.println s!"  pdf: poppler: {c.popSame} = our page, {c.popDiff} differ, {c.popFail} fail"
  else IO.println "  pdf: poppler not run (pdfimages missing or JBIG2_POPPLER=0)"
  if !tool then IO.println "  pdf: jbig2dec not installed, comparison skipped"
  return f

/-- Runs the suite; returns the number of failures. -/
def run : IO Nat := do
  corpusChecks (← Api.haveJbig2dec)

end JBIG2.Tests.Pdf
