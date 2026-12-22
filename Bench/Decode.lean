import JBIG2.Image

/-!
# Compiled decoder benchmark (Plan.md §6, §8.6, task 10.1a, T.88 7.1, Annex D)

    bench [--stages] [--embedded] [--dead-refs] INPUT OUTPUT [GLOBALS]

Decode once and write concatenated P4 pages with jbig2dec's padding convention.
`GLOBALS` is only valid for an embedded stream. Use strict defaults except for
the optional retention tolerance `--dead-refs` for the T.89 stripe cases.

`--stages` reports monotonic elapsed nanoseconds as one JSON object. Parsing
includes embedded segment ordering. Validation includes page selection. Decode
includes page make-up. Output includes PBM formatting, writes and flushing.
Input reads and process startup are outside these intervals.
-/

open JBIG2

private def writePages (output : String) (pages : Array Page) : IO Unit :=
  IO.FS.withFile output .write fun h => do
    for page in pages do
      h.write s!"P4\n{page.width} {page.height}\n".toUTF8
      h.write (page.bitmap.pbm page.defaultPixel)
    h.flush

-- Keep the pure computation inside an IO call between clock reads, as in Bench.MQ.
@[noinline] private def forceStage {α : Type} (f : Unit → Except Error α) :
    ExceptT Error IO α := ExceptT.mk (pure (f ()))

-- Mirror decodeFileWith and decodeEmbeddedWith at the production stage boundaries.
private def staged (inp : Input) (embedded : Bool) (opt : DecodeOptions) (output : String) :
    ExceptT Error IO Unit := do
  let start ← IO.monoNanosNow
  let pf ← forceStage fun _ =>
    if embedded then ParsedFile.orderEmbedded <$> parseEmbedded Limits.default inp
    else parseFile Limits.default inp.main
  let parsed ← IO.monoNanosNow
  let (s, selected) ← forceStage fun _ => do
    let s ← Control.fast.validate Limits.default pf opt.graph
    if embedded then
      let n ← embeddedPage opt s
      return (s, { opt with pages := .only n })
    checkSelection s opt.pages
    return (s, opt)
  let validated ← IO.monoNanosNow
  let pages ← forceStage fun _ => do
    let pages ← decodeStructure Limits.default selected inp s
    if embedded then
      let some p := pages[0]? | throw (Error.malformed .decode 0 0 1)
      return #[p]
    return pages
  let decoded ← IO.monoNanosNow
  writePages output pages
  let written ← IO.monoNanosNow
  IO.println ("{\"parse_ns\":" ++ toString (parsed - start) ++
    ",\"validate_ns\":" ++ toString (validated - parsed) ++
    ",\"decode_ns\":" ++ toString (decoded - validated) ++
    ",\"output_ns\":" ++ toString (written - decoded) ++ "}")

private def run (input output : String) (globals : Option String) (embedded stages : Bool)
    (opt : DecodeOptions) : ExceptT Error IO Unit := do
  let bytes ← IO.FS.readBinFile input
  let g ← globals.mapM fun path => IO.FS.readBinFile path
  if stages then
    return ← staged { main := bytes, globals := g.getD ByteArray.empty } embedded opt output
  let pages ← liftExcept (if embedded then
      (fun p => #[p]) <$> decodeEmbedded Limits.default g bytes opt
    else decodeFile Limits.default bytes opt)
  writePages output pages

private def usage : IO UInt32 := do
  IO.eprintln "usage: bench [--stages] [--embedded] [--dead-refs] INPUT OUTPUT [GLOBALS]"
  return 2

/-- Exit with 0 on success, 1 for a decoder error or 2 for usage and I/O errors. -/
def main (args : List String) : IO UInt32 := do
  let flags := args.takeWhile (·.startsWith "--")
  unless flags.all (fun f => ["--stages", "--embedded", "--dead-refs"].contains f) do
    return ← usage
  let embedded := flags.contains "--embedded"
  let paths := args.drop flags.length
  let input :: output :: rest := paths | return ← usage
  if paths.any (·.startsWith "--") || rest.length > (if embedded then 1 else 0) then
    return ← usage
  let opt : DecodeOptions := { graph := { deadRefs := flags.contains "--dead-refs" } }
  try
    match ← (run input output rest.head? embedded (flags.contains "--stages") opt).run with
    | .ok () => return 0
    | .error e =>
      IO.eprintln s!"bench: {repr e}"
      return 1
  catch e =>
    IO.eprintln s!"bench: {e}"
    return 2
