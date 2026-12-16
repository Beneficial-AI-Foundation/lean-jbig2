import JBIG2Spec.Decode
import JBIG2Encode.Encode

/-!
# Embedded segment order (Plan §§4, 8, T.88 7.1, 7.2.4–5, 8.2 and D.3)

Replay the 90-byte image from `docs/audit/file.md` and exercise the same
cross-buffer reference and release patterns with a generated black symbol.
No external PDFs or corpus files are needed. Both public decoders must meet
the explicit pixel and diagnostic expectations in both option presets.
-/

namespace JBIG2.Tests.EmbeddedOrder

private abbrev Bytes := List UInt8

-- Short headers with one-byte page associations and reference numbers.
private def seg (n : Nat) (kind flags page : UInt8) (refs data : Bytes) : Bytes :=
  be32 n ++ [kind, flags] ++ refs ++ [page] ++ be32 data.length ++ data

private def base : Bytes := be32 1 ++ be32 1 ++ be32 0 ++ be32 0

private def info (n : Nat) (page : UInt8 := 1) : Bytes :=
  seg n 48 0 page [] (base ++ [0x40, 0, 0])

-- A white MMR pixel at the origin. XNOR turns white black, AND resets it.
private def xnor : Bytes := seg 1 38 0 1 [] (base ++ [3, 1, 0x80])
private def andWhite : Bytes := seg 2 38 0 1 [] (base ++ [1, 1, 0x80])

-- Global dictionary 0 retains itself. Text 2 uses and retains dictionary 0.
-- A global comment (extension 62) numbered 3 clears its retention bit.
private def dictData := Encode.dictionaryData (.new 1 1 true)
private def dictionary := seg 0 0 1 0 [] dictData
private def localDict := seg 1 0 1 1 [] dictData

private def text (ref : UInt8) (n : Nat := 2) : Bytes :=
  seg n 7 0x22 1 [ref] (Encode.textData ⟨1, 1, 0, 0, .or⟩ (.new 1 1 true))

private def comment (n : Nat) : Bytes :=
  seg n 62 0x20 0 [0] (be32 0x20000000 ++ [65, 0, 66, 0, 0])

private def release := comment 3

private inductive Result where
  | pixel (number : Nat) (black : Bool)
  | wrongRaster (width height : Nat)
  | failure (e : Error)
  deriving DecidableEq, Repr

private def observe : Except Error Spec.Page → Result
  | .error e => .failure e
  | .ok p =>
    match p.bitmap.width, p.bitmap.height, p.bitmap.rows with
    | 1, 1, [[b]] => .pixel p.number b
    | w, h, _ => .wrongRaster w h

private def graph (offset number detail : Nat) : Result :=
  .failure (.malformed .segmentGraph offset number detail)

private def casesFor (lenient : Bool) : List (String × Bytes × Bytes × Result) :=
  let white := Result.pixel 1 false
  let black := Result.pixel 1 true
  [ ("XNOR alone", [], info 0 ++ xnor, black),
    ("logical painting", [], info 0 ++ xnor ++ andWhite, white),
    ("reversed painting", [], info 0 ++ andWhite ++ xnor, white),
    ("late page information", [], andWhite ++ xnor ++ info 0, white),
    ("local dictionary", [], info 0 ++ localDict ++ text 1, black),
    ("late local dictionary", [], info 0 ++ text 1 ++ localDict, black),
    ("globals in main", [], dictionary ++ info 1 ++ text 0, black),
    ("late globals in main", [], text 0 ++ info 1 ++ dictionary, black),
    ("split dictionary", dictionary, info 1 ++ text 0, black),
    ("text before page information", dictionary, text 0 ++ info 1, black),
    ("release last", [], dictionary ++ info 1 ++ text 0 ++ release, black),
    ("interleaved release", dictionary ++ release, info 1 ++ text 0, black),
    ("shuffled globals", release ++ dictionary, info 1 ++ text 0, black),
    ("both streams shuffled", release ++ dictionary, text 0 ++ info 1, black),
    ("release before text", dictionary ++ comment 1, info 2 ++ text 0 3,
      if lenient then black else graph 30 3 0),
    ("missing dictionary", [], info 1 ++ text 0, graph 30 2 0),
    ("missing after sorting", [], text 0 ++ info 1, graph 0 2 0),
    ("higher-numbered target", dictionary ++ release, text 3 ++ info 1, graph 0 2 3),
    ("duplicate in main", [], info 0 ++ andWhite ++ xnor ++ xnor, graph 90 1 1),
    ("duplicate across buffers", dictionary, info 1 ++ dictionary, graph 30 0 0),
    ("duplicate in globals", release ++ dictionary ++ dictionary, info 1 ++ text 0,
      graph (release.length + dictionary.length) 0 0),
    ("page association in globals", release ++ info 1 ++ dictionary, text 0,
      graph release.length 1 1),
    ("short globals header", release ++ [0], info 1 ++ text 0,
      .failure (.truncated .file release.length 4 1)),
    ("short page payload", [], xnor ++ seg 0 48 0 1 [] [], .failure (.truncated .page 41 4)),
    ("first logical page", [], info 1 2 ++ info 0,
      if lenient then white else .failure (.malformed .decode 0 2 2)) ]

private def results (g m : Bytes) (opt : DecodeOptions) : List (String × Result) :=
  let globals := if g.isEmpty then none else some (pack g)
  let main := pack m
  [ ("fast", observe ((decodeEmbedded Limits.default globals main opt).map Page.toSpec)),
    ("spec", observe (Spec.decodeEmbedded Limits.default globals main opt)) ]

-- Physical parsing keeps globals before main. Logical ordering preserves both
-- source tags and the physical ranges even when neither buffer is sorted.
private def ranges : Bool := Id.run do
  let inp : Input := { globals := pack (release ++ dictionary), main := pack (text 0 ++ info 1) }
  let .ok pf := parseEmbedded Limits.default inp | return false
  let [c, d, t, p] := pf.segments.toList | return false
  let span (s : Segment) := (s.header.number, s.source, s.headerStart, s.dataStart)
  return [c, d, t, p].map span ==
    [(3, .globals, 0, 12), (0, .globals, release.length, release.length + 11),
     (2, .main, 0, 12), (1, .main, (text 0).length, (text 0).length + 11)] &&
    pf.orderEmbedded.segments.toList == [d, p, t, c]

-- D.1 requires ascending storage order. Header 1 is physically at 13 + 60.
private def standalone (opt : DecodeOptions) : Bool :=
  let bytes := pack (fileId ++ [1] ++ be32 1 ++ info 0 ++ andWhite ++ xnor ++ seg 3 49 0 1 [] [])
  let expected := Error.malformed .segmentGraph 73 1 2
  match decodeFile Limits.default bytes opt, Spec.decodeFile Limits.default bytes opt with
  | .error a, .error b => a == expected && b == expected
  | _, _ => false

/-- Exercise both decoders against independent expectations for logical order,
physical offsets, reference validity and release timing. -/
def run : IO Nat := do
  let mut failures := 0
  unless ranges do
    IO.eprintln "  FAIL embedded-order physical ranges"
    failures := failures + 1
  for (mode, lenient, opt) in [("strict", false, DecodeOptions.strict),
      ("lenient", true, DecodeOptions.lenient)] do
    unless standalone opt do
      IO.eprintln s!"  FAIL embedded-order {mode} descending standalone"
      failures := failures + 1
    for (name, g, m, expected) in casesFor lenient do
      for (api, got) in results g m opt do
        unless got = expected do
          IO.eprintln s!"  FAIL embedded-order {mode} {api} {name}\n    expected {repr expected}, got {repr got}"
          failures := failures + 1
  return failures

end JBIG2.Tests.EmbeddedOrder
