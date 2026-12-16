import JBIG2.File
import JBIG2.Structure

/-!
# Segment dump: the JSON-lines rendering of a parsed stream (Plan.md §5.2 "Segments and pages", §10 differential tests; T.88 7.2, Annex D; task 1.8a)

The formatting logic of `lake exe segment-dump` (the exe root is `Tests/SegmentDumpMain.lean`,
which only parses arguments and reads files). The output is the format shared with the
independent walker `scripts/walk-segments.py` (task 1.8b, recorded in `docs/corpus.md`):
UTF-8 JSON lines, keys in a fixed order, no spaces.

* `{"kind":"file","org":…,"ext":…,"pages":…}` — the file header (D.4); `"embedded"`,
  `false`, `null` for the embedded organisation (D.3).
* one `{"kind":"seg",…}` line per segment in stream order (globals first): `src`, `num`,
  `type` (raw code, `SegmentType.toCode`), `page`, `refs`, `retain` (every retention bit as
  stored, least significant first — `SegmentHeader.retention` already holds all of them: 5 in
  the short form, `8 × ⌈(count+1)/8⌉` in the long form, 7.2.4), `dnr` (flags bit 7), `hdr` and
  `data` (offsets in the segment's own buffer), `len` (the data length used, as measured for
  an unknown length, 7.2.7) and `unknown` (the header declared `0xFFFFFFFF`).
* `{"kind":"end","segments":…,"trailing":…}` (`trailing`: bytes after an end-of-file segment
  in the main buffer).
* with `--validate` only, a last `{"kind":"valid","ok":…}` line (`JBIG2.validate` with
  `Limits.default`).

Any parse error prints the single line `{"kind":"error"}` and exits with status 1.

`run` is a suite of format unit tests on hand-built `ParsedFile`s (no corpus needed).
-/

namespace JBIG2.Tests.SegmentDump

open JBIG2

/-- A JSON boolean. -/
def jBool (b : Bool) : String := if b then "true" else "false"

/-- A JSON list of already rendered items, without spaces. -/
def jList (xs : List String) : String := "[" ++ ",".intercalate xs ++ "]"

/-- The first line: the file header, or the embedded organisation when there is none. -/
def fileLine (h : Option FileHeader) : String :=
  match h with
  | none => "{\"kind\":\"file\",\"org\":\"embedded\",\"ext\":false,\"pages\":null}"
  | some fh =>
    let org := match fh.organisation with
      | .sequential => "sequential"
      | .randomAccess => "random"
    let pages := match fh.pageCount with
      | some n => toString n
      | none => "null"
    s!"\{\"kind\":\"file\",\"org\":\"{org}\",\"ext\":{jBool fh.extTemplates},\"pages\":{pages}}"

/-- The name of a source buffer. -/
def srcName : Source → String
  | .main => "main"
  | .globals => "globals"

/-- One segment line. -/
def segLine (s : Segment) : String :=
  let h := s.header
  let refs := jList (h.referred.map toString)
  let retain := jList (h.retention.map fun b => if b then "1" else "0")
  "{\"kind\":\"seg\",\"src\":\"" ++ srcName s.source ++ "\",\"num\":" ++ toString h.number ++
    ",\"type\":" ++ toString h.type.toCode ++ ",\"page\":" ++ toString h.page ++
    ",\"refs\":" ++ refs ++ ",\"retain\":" ++ retain ++
    ",\"dnr\":" ++ jBool h.deferredNonRetain ++
    ",\"hdr\":" ++ toString s.headerStart ++ ",\"data\":" ++ toString s.dataStart ++
    ",\"len\":" ++ toString s.dataLen ++ ",\"unknown\":" ++ jBool h.dataLength.isNone ++ "}"

/-- The end line. -/
def endLine (pf : ParsedFile) : String :=
  s!"\{\"kind\":\"end\",\"segments\":{pf.segments.size},\"trailing\":{pf.trailing}}"

/-- The validation verdict line (`--validate` only). -/
def validLine (ok : Bool) : String := s!"\{\"kind\":\"valid\",\"ok\":{jBool ok}}"

/-- The single line printed on a parse error. -/
def errorLine : String := "{\"kind\":\"error\"}"

/-- The lines of a successfully parsed stream (without the validation line). -/
def lines (pf : ParsedFile) : List String :=
  fileLine pf.header :: (pf.segments.toList.map segLine ++ [endLine pf])

/-- Whether `validate` (with `Limits.default` and the default options) accepts the stream. -/
def validOk (pf : ParsedFile) : Bool :=
  match validate Limits.default pf with
  | .ok _ => true
  | .error _ => false

/-- The whole output and exit status for a parse result: the dump (plus the validation line
when `withValid`) and 0, or the error line and 1. -/
def render (r : Except Error ParsedFile) (withValid : Bool) : List String × UInt32 :=
  match r with
  | .error _ => ([errorLine], 1)
  | .ok pf => (lines pf ++ (if withValid then [validLine (validOk pf)] else []), 0)

/-- Parses the input: a file (`parseFile`) when `embedded` is false and there is no globals
stream, else the embedded organisation (`parseEmbedded`). -/
def parse (embedded : Bool) (main : ByteArray) (globals : Option ByteArray) :
    Except Error ParsedFile :=
  match embedded, globals with
  | false, none => parseFile Limits.default main
  | _, g => parseEmbedded Limits.default { main, globals := g.getD ByteArray.empty }

/-! ## Format unit tests -/

/-- Runs one named check, printing a line on failure; returns 1 on failure, 0 on success. -/
def expect (name : String) (ok : Bool) : IO Nat := do
  if ok then return 0
  IO.eprintln s!"  FAIL segmentdump: {name}"
  return 1

/-- Compares a rendered string with the expected one, printing both on failure. -/
def expectEq (name : String) (got want : String) : IO Nat := do
  if got == want then return 0
  IO.eprintln s!"  FAIL segmentdump: {name}\n    got:  {got}\n    want: {want}"
  return 1

/-- A hand-built short-form segment: page information, number 0, page 1. -/
def segA : Segment :=
  { header := { number := 0, type := .pageInfo, deferredNonRetain := false,
                pageAssocLong := false, longForm := false,
                retention := [false, false, false, false, false], referred := [], page := 1,
                dataLength := some 19 },
    source := .main, headerStart := 13, dataStart := 24, dataLen := 19 }

/-- A hand-built long-form segment from the globals buffer: 9 references (16 retention bits),
deferred non-retain, unknown length, 4-byte page association. -/
def segB : Segment :=
  { header := { number := 300, type := .immediateGeneric, deferredNonRetain := true,
                pageAssocLong := true, longForm := true,
                retention := [true, false, true, false, false, false, false, false,
                              false, false, false, false, false, false, false, true],
                referred := [1, 2, 3, 4, 5, 6, 7, 8, 260], page := 70000,
                dataLength := none },
    source := .globals, headerStart := 0, dataStart := 46, dataLen := 123 }

/-- A segment of a reserved type (raw code 63). -/
def segC : Segment :=
  { header := { number := 7, type := SegmentType.ofCode 63, deferredNonRetain := false,
                pageAssocLong := false, longForm := false,
                retention := [true, true, false, false, true], referred := [5], page := 0,
                dataLength := some 0 },
    source := .main, headerStart := 5, dataStart := 17, dataLen := 0 }

/-- Format unit tests on hand-built `ParsedFile`s; returns the number of failures. -/
def run : IO Nat := do
  let mut f := 0
  -- file lines
  f := f + (← expectEq "file sequential"
    (fileLine (some { organisation := .sequential, extTemplates := false, pageCount := some 3 }))
    "{\"kind\":\"file\",\"org\":\"sequential\",\"ext\":false,\"pages\":3}")
  f := f + (← expectEq "file random unknown pages"
    (fileLine (some { organisation := .randomAccess, extTemplates := true, pageCount := none }))
    "{\"kind\":\"file\",\"org\":\"random\",\"ext\":true,\"pages\":null}")
  f := f + (← expectEq "file embedded" (fileLine none)
    "{\"kind\":\"file\",\"org\":\"embedded\",\"ext\":false,\"pages\":null}")
  -- segment lines
  f := f + (← expectEq "seg short form" (segLine segA)
    ("{\"kind\":\"seg\",\"src\":\"main\",\"num\":0,\"type\":48,\"page\":1,\"refs\":[]," ++
     "\"retain\":[0,0,0,0,0],\"dnr\":false,\"hdr\":13,\"data\":24,\"len\":19,\"unknown\":false}"))
  f := f + (← expectEq "seg long form, globals, unknown length" (segLine segB)
    ("{\"kind\":\"seg\",\"src\":\"globals\",\"num\":300,\"type\":38,\"page\":70000," ++
     "\"refs\":[1,2,3,4,5,6,7,8,260],\"retain\":[1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1]," ++
     "\"dnr\":true,\"hdr\":0,\"data\":46,\"len\":123,\"unknown\":true}"))
  f := f + (← expectEq "seg reserved type" (segLine segC)
    ("{\"kind\":\"seg\",\"src\":\"main\",\"num\":7,\"type\":63,\"page\":0,\"refs\":[5]," ++
     "\"retain\":[1,1,0,0,1],\"dnr\":false,\"hdr\":5,\"data\":17,\"len\":0,\"unknown\":false}"))
  -- whole renderings
  let pf : ParsedFile :=
    { header := some { organisation := .sequential, extTemplates := false, pageCount := some 1 },
      segments := #[segA], trailing := 2 }
  let (ls, code) := render (.ok pf) false
  f := f + (← expect "render: 3 lines, exit 0" (ls.length == 3 && code == 0))
  f := f + (← expectEq "render: end line" (ls.getLastD "")
    "{\"kind\":\"end\",\"segments\":1,\"trailing\":2}")
  let (lv, cv) := render (.ok pf) true
  f := f + (← expect "render --validate: 4 lines, exit 0" (lv.length == 4 && cv == 0))
  -- a page without end-of-page and with trailing bytes is not valid
  f := f + (← expectEq "render --validate: verdict" (lv.getLastD "")
    "{\"kind\":\"valid\",\"ok\":false}")
  let empty : ParsedFile := { header := none, segments := #[], trailing := 0 }
  f := f + (← expectEq "render embedded empty"
    ("\n".intercalate (render (.ok empty) true).1)
    ("{\"kind\":\"file\",\"org\":\"embedded\",\"ext\":false,\"pages\":null}\n" ++
     "{\"kind\":\"end\",\"segments\":0,\"trailing\":0}\n{\"kind\":\"valid\",\"ok\":true}"))
  let (le, ce) := render (.error (Error.malformed .segment 5 0)) true
  f := f + (← expect "render error" (le == [errorLine] && ce == 1))
  -- through the parser: a truncated file is an error; an embedded empty stream is not
  f := f + (← expect "parse: truncated file header"
    ((render (parse false (ByteArray.mk #[0x97, 0x4A]) none) false).2 == 1))
  f := f + (← expect "parse: empty embedded"
    ((render (parse true ByteArray.empty none) false).1.length == 2))
  return f

end JBIG2.Tests.SegmentDump
