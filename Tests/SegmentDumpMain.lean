import Tests.SegmentDump

/-!
# `lake exe segment-dump` (Plan.md §5.2, §10; T.88 7.2, Annex D; task 1.8a)

The executable root of the segment dump; the formatting lives in `Tests/SegmentDump.lean`.
This module defines `main`, so it is never imported by `Tests/Main.lean`.

Usage:

    segment-dump [--validate] <file> [globals]
    segment-dump [--validate] --embedded <stream> [globals]

`<file>` alone is parsed as a JBIG2 file (sequential or random access, D.1, D.2); with
`--embedded`, or when a globals stream is given, the input is the embedded organisation
(D.3), the globals stream parsed first. Prints the JSON lines of `Tests/SegmentDump.lean` on
stdout. Exit status: 0 on success, 1 on a parse error (output `{"kind":"error"}`), 2 on a
usage or read error (message on stderr).
-/

open JBIG2.Tests.SegmentDump

/-- Command-line options. -/
structure DumpArgs where
  /-- Print the validation verdict line. -/
  withValid : Bool := false
  /-- Parse the main stream as the embedded organisation. -/
  embedded : Bool := false
  /-- Positional arguments: the main stream, then optionally the globals stream. -/
  paths : List String := []

/-- Collects the flags and positional arguments; `none` on an unknown flag. -/
def parseArgs : List String → DumpArgs → Option DumpArgs
  | [], a => some { a with paths := a.paths.reverse }
  | "--validate" :: rest, a => parseArgs rest { a with withValid := true }
  | "--embedded" :: rest, a => parseArgs rest { a with embedded := true }
  | p :: rest, a =>
    if p.startsWith "--" then none else parseArgs rest { a with paths := p :: a.paths }

/-- The usage message. -/
def usage : String :=
  "usage: segment-dump [--validate] <file> [globals]\n" ++
  "       segment-dump [--validate] --embedded <stream> [globals]"

/-- Reads a file; prints a message on stderr and returns `none` when it cannot be read. -/
def readInput (p : String) : IO (Option ByteArray) := do
  try return some (← IO.FS.readBinFile p)
  catch e => IO.eprintln s!"segment-dump: cannot read {p}: {e}"; return none

/-- Entry point (module doc). -/
def main (args : List String) : IO UInt32 := do
  let some a := parseArgs args {}
    | IO.eprintln usage; return 2
  let (mainPath, globalsPath) := match a.paths with
    | [m] => (some m, none)
    | [m, g] => (some m, some g)
    | _ => (none, none)
  let some mainPath := mainPath
    | IO.eprintln usage; return 2
  let some mainBytes ← readInput mainPath | return 2
  let mut globals : Option ByteArray := none
  if let some g := globalsPath then
    let some b ← readInput g | return 2
    globals := some b
  let (ls, code) := render (parse a.embedded mainBytes globals) a.withValid
  let out ← IO.getStdout
  for l in ls do out.putStrLn l
  out.flush
  return code
