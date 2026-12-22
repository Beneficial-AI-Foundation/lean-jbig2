import JBIG2Spec.Decode
import JBIG2Encode.Encode
import JBIG2Encode.Halftone

/-!
# Bounded decoder regressions (Plan §8.9, T.88 §§6–8 and Annexes B, D)

The fixtures use reference-encoder writers and stay in memory. Every file has a
one-pixel page. Each expectation is a complete diagnostic or the final pixel.
Run both the production and specification decoders under the same limits.
-/

namespace JBIG2.Tests.Adversarial

open Encode.File

private abbrev Bytes := List UInt8

private def info : PageInfo :=
  ⟨1, 1, 0, 0, ⟨true, true, false, .or, false, true⟩, false, 0⟩

private def region : RegionInfo := ⟨1, 1, 0, 0, .or⟩
private def dot : Spec.Bitmap := .new 1 1 true

private def start (pi : PageInfo) : Builder :=
  (Builder.add {} .pageInfo 1 (pageInfoData pi)).2

private def add (b : Builder) (kind : SegmentType) (bytes : Bytes)
    (refs : List Nat := []) (keep := false) : Builder :=
  (b.add kind 1 bytes refs keep).2

private def finish (b : Builder) : ByteArray :=
  let b := add b .endOfPage Encode.serialiseEndOfPage
  (b.add .endOfFile 0 Encode.serialiseEndOfFile).2.file 1

private inductive Outcome where
  | pixel (black : Bool)
  | reject (error : Error)
  | wrongPage
  deriving DecidableEq, Repr

private def observe : Except Error (Array Spec.Page) → Outcome
  | .error e => .reject e
  | .ok ps =>
    match ps.toList with
    | [p] =>
      match p.number, p.bitmap.width, p.bitmap.height, p.bitmap.rows with
      | 1, 1, 1, [[v]] => .pixel v
      | _, _, _, _ => .wrongPage
    | _ => .wrongPage

private structure Case where
  name : String
  body : Builder
  want : Outcome
  limits : Limits := Limits.tight
  rule : Option Rule := none

private def dict : Bytes := Encode.dictionaryData dot
private def source := add (start info) .symbolDict dict [] true

-- 6.5.10. Only an export decision is coded, for one imported symbol.
private def reexport (run : Int) : Bytes :=
  let hd := { Encode.dictionaryHeader with numNewSyms := 0 }
  let p := Spec.SymbolDict.Params.ofHeader hd [dot]
  let items : List Encode.SymbolDict.Item := [.int .iaex (some 0), .int .iaex (some run)]
  Encode.serSymbolDictHeader hd ++ Encode.MQ.encodeFresh (Encode.SymbolDict.contextsSize p)
    (items.flatMap (Encode.SymbolDict.itemPairs p))

private def showSymbol (b : Builder) : Builder :=
  add b .immediateLosslessText (Encode.textData region dot) [b.next - 1]

-- CVE-2021-30860, CVE-2022-38171, CVE-2022-38784. First exercise
-- the sum over two live dictionaries. Then let a 32-bit declaration pass
-- the individual check, so a single imported symbol takes the total to
-- 2^32. The tight total limit still applies before any new symbols.
private def dictionaries : List Case :=
  let two := add source .symbolDict dict [] true
  let hd := { Encode.dictionaryHeader with numNewSyms := 0xffffffff }
  let huge := add source .symbolDict (Encode.serSymbolDictHeader hd) [1]
  let empty := { Encode.dictionaryHeader with numNewSyms := 0, numExSyms := 0 }
  let noSymbols := Encode.SymbolDict.encodeArithBytes
    (Spec.SymbolDict.Params.ofHeader empty []) { classes := [], exportFlags := [] }
  [ { name := "sum of imported symbols", body := add two .immediateLosslessText
        (Encode.textData region dot) [1, 2]
      limits := { Limits.tight with maxSymbolsTotal := 1 }
      want := .reject (.limitExceeded .symbolsTotal .text 135 2 1) },
    { name := "32-bit count plus one imported symbol", body := huge
      limits := { Limits.tight with maxSymbolsPerDict := 0xffffffff }
      want := .reject (.limitExceeded .symbolsTotal .symbolDict 95 4294967296 16384) },
    -- CVE-2009-0195, CVE-2009-0196. Cover zero total and a real
    -- imported symbol, then change just the length of the export run.
    { name := "empty dictionary", body := add (start info) .symbolDict
        (Encode.serSymbolDictHeader empty ++ noSymbols), want := .pixel false },
    { name := "re-export with no new symbols"
      body := showSymbol (add source .symbolDict (reexport 1) [1] true)
      want := .pixel true },
    { name := "export run past dictionary", body := add source .symbolDict (reexport 2) [1]
      want := .reject (.malformed .symbolDict 96 0 9) } ]

-- CVE-2017-7976, CVE-2020-12268. A visible black pixel is the control
-- for clipping at the boundary of a text region and of the page.
private def instanceAt (x : Int) : Builder :=
  let hd := Encode.textHeader region
  let p := Spec.Text.Params.ofHeader hd [dot] 0
  let plan : Encode.Text.Plan :=
    { dt0 := 1, strips := [{ dt := 1, insts := [{ s := x, t := 0, id := 0 }] }] }
  add source .immediateLosslessText
    (Encode.serTextRegionHeader hd ++ Encode.Text.encodeArithBytes p plan) [1]

private def placeAt (x y : Nat) : Builder :=
  let hd := Encode.genericHeader { region with x, y }
  add (start info) .immediateLosslessGeneric (genericData hd dot)

private def geometry : List Case :=
  let generic := Encode.genericHeader region
  let invalid := { generic with atPixels := [⟨0, 1⟩] }
  let prior := add (start info) .intermediateGeneric (genericData generic dot) [] true
  let wider : RefineRegionHeader := ⟨{ region with width := 2 }, ⟨1, false⟩, []⟩
  let large := { generic with region := { region with width := 4096, height := 4096 } }
  [ { name := "instance on page", body := instanceAt 0, want := .pixel true },
    { name := "instance far left", body := instanceAt (-2147483647), want := .pixel false },
    { name := "instance far right", body := instanceAt 2147483647, want := .pixel false },
    { name := "region on page", body := placeAt 0 0, want := .pixel true },
    { name := "region far outside page", body := placeAt 0xffffffff 0xffffffff
      want := .pixel false },
    { name := "adaptive pixel in future row", body := add (start info) .immediateGeneric
        (Encode.serGenericRegionHeader invalid), want := .reject (.malformed .generic 74 3 1) },
    { name := "refinement wider than its reference"
      body := add prior .immediateRefine (refineData wider dot (.new 2 1 true)) [1]
      want := .reject (.malformed .refine 90 0 3) },
    { name := "large region in tiny page", body := add (start info) .immediateGeneric
        (Encode.serGenericRegionHeader large)
      want := .reject (.limitExceeded .pageArea .generic 74 16777216 4194304) } ]

-- CVE-2016-9601. Two patterns require one grey plane. Check the cell
-- product in Nat before processing any plane or optional skip mask.
private def grid : Case :=
  let pd : PatternDictHeader := ⟨true, 0, 1, 1, 1⟩
  let data := Encode.Halftone.patternDictData pd [.new 1 1 false, dot]
  let ht : HalftoneHeader :=
    { region, flags := ⟨false, 0, true, .or, false⟩, gridWidth := 65536, gridHeight := 65536,
      gridX := 0, gridY := 0, vecX := 256, vecY := 0 }
  let b := add (start info) .patternDict data [] true
  { name := "grid with 2^32 cells", body := add b .immediateHalftone
      (Encode.serHalftoneHeader ht) [1]
    want := .reject (.limitExceeded .gridCells .halftone 115 4294967296 65536) }

-- CVE-2017-7975. Use a dictionary's DH selector to exercise the table
-- with no active codes, even if construction accepted the empty code set.
private def tables : List Case :=
  let mk := fun (n len : Nat) =>
    let tbl : UserTable :=
      { header := { oob := false, prefixSize := 1, rangeSize := 1, low := 0, high := n }
        lines := List.replicate n (len, 0), lowerPref := len, upperPref := len }
    add (start info) .tables tbl.data [] true
  let flags := { Encode.dictionaryHeader.flags with huff := true, template := 0, huffDH := 3 }
  let hd := { Encode.dictionaryHeader with flags, atPixels := [] }
  [ { name := "three one-bit codes", body := mk 1 1
      want := .reject (.malformed .huffman 63 53 7) },
    { name := "no active codes", body := add (mk 1 0) .symbolDict
        (Encode.serSymbolDictHeader hd ++ [0]) [1], want := .reject (.malformed .huffman 86) },
    { name := "too many Huffman lines", body := mk 255 0
      want := .reject (.limitExceeded .huffmanLines .huffman 126 257 256) } ]

-- CVE-2009-1183. These horizontal modes consume bits but never move
-- the output cursor. Eight pairs end exactly on a byte boundary.
private def stalled : Case :=
  let hd : GenericRegionHeader := ⟨region, ⟨true, 0, false, false⟩, []⟩
  let bits := Encode.Mmr.modeCode .horizontal ++
    Encode.Mmr.runBits false 0 ++ Encode.Mmr.runBits true 0
  let payload := Encode.Mmr.packBits (List.replicate 8 bits).flatten
  { name := "MMR zero-width run pairs"
    body := add (start info) .immediateGeneric (Encode.serGenericRegionHeader hd ++ payload)
    want := .reject (.truncated .mmr 93) }

-- CVE-2019-9543, CVE-2019-9545. The nested text region combines
-- two instances of an earlier symbol. Repeating the dependency reuses
-- the preceding dictionary's single export at each level.
private def aggregate : Bytes :=
  let hd := { Encode.dictionaryHeader with
    flags := { Encode.dictionaryHeader.flags with refAgg := true, rTemplate := 1 } }
  let p := Spec.SymbolDict.Params.ofHeader hd [dot]
  let text : Encode.Text.Plan :=
    { dt0 := 1, strips := [{ dt := 1, insts := List.replicate 2 { s := 0, t := 0, id := 0 } }] }
  let sym : Encode.SymbolDict.Sym := { bitmap := dot, coding := .aggregate text }
  let plan : Encode.SymbolDict.Plan :=
    { classes := [{ height := 1, syms := [sym] }], exportFlags := [false, true] }
  Encode.serSymbolDictHeader hd ++ Encode.SymbolDict.encodeArithBytes p plan

private def dependencies : List Case :=
  let chain := (List.range 16).foldl
    (fun b _ => add b .symbolDict aggregate [b.next - 1] true) source
  let ahead := add (start info) .symbolDict (reexport 1) [2] true
  let unknown := start { info with height := unknownPageHeight, striped := true, maxStripe := 1 }
  [ { name := "nested aggregate chain", body := showSymbol chain, want := .pixel true },
    { name := "nested aggregate depth limited by segment budget", body := showSymbol chain
      limits := { Limits.tight with maxSegments := 12 }
      want := .reject (.limitExceeded .segments .file 391 13 12) },
    { name := "nested aggregate instance limit", body := showSymbol chain
      limits := { Limits.tight with maxTextInstances := 1 }
      want := .reject (.limitExceeded .textInstances .symbolDict 98 2 1) },
    { name := "forward reference", body := add ahead .symbolDict dict [] true
      want := .reject (.malformed .segmentGraph 43 1 2), rule := some .refNotSmaller },
    { name := "two-segment cycle", body := add ahead .symbolDict (reexport 1) [1] true
      want := .reject (.malformed .segmentGraph 43 1 2), rule := some .refNotSmaller },
    { name := "unknown height without stripe end", body := unknown
      want := .reject (.malformed .page 54 0 6) } ]

private def check (c : Case) : IO Nat := do
  let bytes := finish c.body
  let L := c.limits
  -- Verify the complete wire fixture even in the case where the smaller
  -- per-case segment budget intentionally stops parsing partway through.
  let .ok pf := parseFile Limits.tight bytes | do
    IO.eprintln s!"  FAIL {c.name} did not parse"
    return 1
  let rule := match validateV L pf with
    | .error v => some v.rule
    | .ok _ => none
  let mut failures := 0
  unless rule == c.rule do
    IO.eprintln s!"  FAIL {c.name} expected graph {repr c.rule}, got {repr rule}"
    failures := failures + 1
  let fast := (decodeFile L bytes).map (Array.map Page.toSpec)
  let spec := Spec.decodeFile L bytes
  for (api, got) in [("production", observe fast), ("spec", observe spec)] do
    unless got == c.want do
      IO.eprintln s!"  FAIL {api} {c.name} expected {repr c.want}, got {repr got}"
      failures := failures + 1
  return failures

/-- Check every Plan §8.9 class on complete sequential files under bounded limits. -/
def run : IO Nat := do
  let cases := dictionaries ++ geometry ++ [grid] ++ tables ++ [stalled] ++ dependencies
  let mut failures := 0
  for c in cases do
    failures := failures + (← check c)
  IO.println s!"  adversarial: {cases.length} fixtures, production and specification"
  return failures

end JBIG2.Tests.Adversarial
