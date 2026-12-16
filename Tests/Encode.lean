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

private def checkPage (L : Limits) (fmt : Format) (p : Page) : Bool := Id.run do
  let some data := encodeGeneric L fmt p | return false
  let parsed := match fmt with
    | .sequential => parseFile L data
    | .embedded => parseEmbedded L { main := data }
  let .ok pf := parsed | return false
  let types : List SegmentType := [.pageInfo, .immediateLosslessGeneric] ++
    (if p.info.striped then [.endOfStripe] else []) ++
    (if fmt == .sequential then [.endOfPage, .endOfFile] else [])
  if pf.segments.toList.map (·.header.type) != types then return false
  match fmt with
  | .sequential =>
    let .ok pages := decodeFile L data | return false
    let [q] := pages.toList | return false
    return samePage p q
  | .embedded =>
    let .ok q := decodeEmbedded L none data | return false
    return samePage p q

private def casesFor (fmt : Format) : List (String × Bool) := Id.run do
  let ok := checkPage Limits.tight fmt
  let reject := fun p => (encodeGeneric Limits.tight fmt p).isNone
  let p := sample 17 6 false .or false
  let i := p.info
  let stripe := { i with
    striped := true, maxStripe := 6,
    flags := { i.flags with lossless := false, refinements := true, auxBuffers := true } }
  let unknown := { stripe with height := unknownPageHeight }
  let n := if fmt == .sequential then 4 else 2
  let exactLimit : Limits := { Limits.tight with
    maxSegments := n, maxDecodedBytes := 18,
    maxPageArea := 102, maxPageSide := 17, maxPages := 1, maxReferredSegments := 0 }
  let mut cases := [
    ("single pixel", ok (sample 1 1 false .or false)),
    ("byte aligned", ok (sample 16 9 true .and false)),
    ("striped", ok { p with number := 255, info := stripe }),
    ("unknown height", ok { p with number := 256, info := unknown }),
    ("wide fields", ok { p with
      number := 0xFFFFFFFF,
      info := { i with xRes := 0xFFFFFFFF, yRes := 0 } }),
    ("exact limits", checkPage exactLimit fmt p),
    ("segment budget", (encodeGeneric { exactLimit with maxSegments := n - 1 } fmt p).isNone),
    ("byte budget", (encodeGeneric { exactLimit with maxDecodedBytes := 17 } fmt p).isNone),
    ("area budget", (encodeGeneric { exactLimit with maxPageArea := 101 } fmt p).isNone),
    ("global page", reject { p with number := 0 }),
    ("number overflow", reject { p with number := 2^32 }),
    ("resolution overflow", reject { p with info := { i with yRes := 2^32 } }),
    ("mismatched raster", reject { p with info := { i with width := 18 } }),
    ("mismatched default", reject { p with defaultPixel := true }),
    ("missing stripe", reject { p with info := { unknown with striped := false } }),
    ("short stripe", reject { p with info := { stripe with maxStripe := 3 } }),
    ("invalid default operator", reject (sample 9 3 false .replace true))]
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
  for fmt in [Format.sequential, .embedded] do
    for (name, ok) in casesFor fmt do
      unless ok do
        IO.eprintln s!"  FAIL encode: {repr fmt} {name}"
        failures := failures + 1
  return failures

end JBIG2.Tests.Encode
