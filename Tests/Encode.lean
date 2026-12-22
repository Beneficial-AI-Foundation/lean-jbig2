import JBIG2Encode.Encode

/-!
# Reference page round trips (Plan.md §§4 C12, 5.3, 9)

Check the segment sequence (T.88 Annex D), then run the public strict decoders.
Compare the complete page information (7.4.8), association, default pixel and all
visible pixels after composition (8.2), including mandatory XOR and XNOR.
-/

namespace JBIG2.Tests.Encode

open JBIG2.Encode

private def sample (w h : Nat) (fill : Bool) (op : CombOp) (allow : Bool)
    (uniform := false) : Page := Id.run do
  let mut b := Bitmap.alloc w h (!fill)
  for y in [0:h] do
    for x in [0:w] do
      b := b.set x y (if uniform then fill else (x + 3*y + x*y) % 5 < 2)
  let flags : PageFlags := {
    lossless := true, refinements := false, defaultPixel := fill,
    defaultOp := op, auxBuffers := false, opOverride := allow }
  return {
    number := 1, bitmap := b, defaultPixel := fill,
    info := { width := w, height := h, xRes := 11811, yRes := 23622, flags,
              striped := false, maxStripe := 0 } }

private def samePage (p q : Page) : Bool :=
  p.number == q.number && p.info == q.info && p.defaultPixel == q.defaultPixel &&
    p.bitmap.toSpec == q.bitmap.toSpec

private def encoder (symbols : Bool) :=
  if symbols then encodeSymbols else encodeGeneric

private def checkPage (symbols : Bool) (L : Limits) (fmt : Format) (p : Page) : Bool := Id.run do
  let some data := encoder symbols L fmt p | return false
  let parsed := match fmt with
    | .sequential => parseFile L data
    | .embedded => parseEmbedded L { main := data }
  let .ok pf := parsed | return false
  let body : List SegmentType := if symbols then [.symbolDict, .immediateLosslessText]
    else [.immediateLosslessGeneric]
  let types : List SegmentType := [.pageInfo] ++ body ++
    (if p.info.striped then [.endOfStripe] else []) ++
    (if fmt == .sequential then [.endOfPage, .endOfFile] else [])
  if pf.segments.toList.map (·.header.type) != types then return false
  if symbols then
    let some dict := pf.segments[1]? | return false
    let some region := pf.segments[2]? | return false
    if !dict.header.retainSelf || region.header.referred != [dict.header.number] then
      return false
  match fmt with
  | .sequential =>
    let .ok pages := decodeFile L data | return false
    let [q] := pages.toList | return false
    return samePage p q
  | .embedded =>
    let .ok q := decodeEmbedded L none data | return false
    return samePage p q

private def casesFor (symbols : Bool) (fmt : Format) : List (String × Bool) := Id.run do
  let encode := encoder symbols
  let ok := checkPage symbols Limits.tight fmt
  let reject := fun p => (encode Limits.tight fmt p).isNone
  let p := sample 17 6 false .or false
  let i := p.info
  let stripe := { i with
    striped := true, maxStripe := 6,
    flags := { i.flags with lossless := false, refinements := true, auxBuffers := true } }
  let unknown := { stripe with height := unknownPageHeight }
  let n := (if fmt == .sequential then 4 else 2) + symbols.toNat
  let exactLimit : Limits := { Limits.tight with
    maxSegments := n, maxDecodedBytes := 18,
    maxPageArea := 102, maxPageSide := 17, maxPages := 1, maxReferredSegments := symbols.toNat,
    maxSymbolSide := 17, maxSymbolsPerDict := 1, maxSymbolsTotal := 1,
    maxTextInstances := 1, maxRetainedBytes := if symbols then 36 else 18, maxWork := 102 }
  -- Each 17-bit row needs three bytes. Unknown height initially costs zero,
  -- then one raster after painting and releasing any referred dictionary.
  let oneRaster := { exactLimit with maxSegments := n + 1, maxRetainedBytes := 18 }
  let growing := { p with info := unknown }
  let mut cases := [
    ("single pixel", ok (sample 1 1 false .or false)),
    ("byte aligned", ok (sample 16 9 true .and false)),
    ("striped", ok { p with number := 255, info := stripe }),
    ("unknown height", ok { p with number := 256, info := unknown }),
    ("wide fields", ok { p with
      number := 0xFFFFFFFF,
      info := { i with xRes := 0xFFFFFFFF, yRes := 0 } }),
    ("exact limits", checkPage symbols exactLimit fmt p),
    ("retained bytes", (encode { exactLimit with maxRetainedBytes :=
      exactLimit.maxRetainedBytes - 1 } fmt p).isNone),
    ("unknown height one buffer", checkPage symbols oneRaster fmt growing),
    ("unknown height short buffer",
      (encode { oneRaster with maxRetainedBytes := 17 } fmt growing).isNone),
    ("single pixel no buffer", (encode
      { Limits.tight with maxDecodedBytes := 1, maxRetainedBytes := 0 } fmt
      (sample 1 1 false .or false)).isNone),
    ("segment budget", (encode { exactLimit with maxSegments := n - 1 } fmt p).isNone),
    ("byte budget", (encode { exactLimit with maxDecodedBytes := 17 } fmt p).isNone),
    ("area budget", (encode { exactLimit with maxPageArea := 101 } fmt p).isNone),
    ("global page", reject { p with number := 0 }),
    ("number overflow", reject { p with number := 2^32 }),
    ("resolution overflow", reject { p with info := { i with yRes := 2^32 } }),
    ("mismatched raster", reject { p with info := { i with width := 18 } }),
    ("mismatched default", reject { p with defaultPixel := true }),
    ("missing stripe", reject { p with info := { unknown with striped := false } }),
    ("short stripe", reject { p with info := { stripe with maxStripe := 3 } }),
    ("invalid default operator", reject (sample 9 3 false .replace true))]
  if symbols then
    let fail := fun L => (encode L fmt p).isNone
    let dictBytes := (dictionaryData (sourceBitmap p)).length
    let scaled := { exactLimit with workBase := 102 - dictBytes, workPerByte := 1 }
    cases := [
      ("symbol side", fail { exactLimit with maxSymbolSide := 16 }),
      ("dictionary count", fail { exactLimit with maxSymbolsPerDict := 0 }),
      ("symbol count", fail { exactLimit with maxSymbolsTotal := 0 }),
      ("instance count", fail { exactLimit with maxTextInstances := 0 }),
      ("reference count", fail { exactLimit with maxReferredSegments := 0 }),
      ("work limit", fail { exactLimit with maxWork := 101 }),
      ("segment work exact", checkPage symbols scaled fmt p),
      ("segment work short", fail { scaled with workBase := scaled.workBase - 1 })] ++ cases
  for op in [CombOp.or, .and, .xor, .xnor] do
    for fill in [false, true] do
      let label := s!"{repr op} on {fill}"
      cases := (s!"override {label}", ok (sample 9 4 fill op true)) :: cases
      let mixed := sample 13 5 fill op false
      if (op == .or && fill) || (op == .and && !fill) then
        cases := (s!"unpaintable {label}", reject mixed) ::
          (s!"uniform {label}", ok (sample 13 5 fill op false true)) :: cases
      else
        cases := (s!"mandatory {label}", ok mixed) :: cases
  return cases

/-- Run all page cases in both organisations. -/
def run : IO Nat := do
  let mut failures := 0
  for symbols in [false, true] do
    let path := if symbols then "symbols" else "generic"
    for fmt in [Format.sequential, .embedded] do
      for (name, ok) in casesFor symbols fmt do
        unless ok do
          IO.eprintln s!"  FAIL encode: {path} {repr fmt} {name}"
          failures := failures + 1
  return failures

end JBIG2.Tests.Encode
