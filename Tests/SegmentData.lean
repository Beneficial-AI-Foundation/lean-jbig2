import JBIG2.SegmentData
import JBIG2.File
import JBIG2Encode.File
import JBIG2Encode.Halftone
import JBIG2Spec.Decode

/-!
# Unit tests: data headers of the coded segment types (task 1.5)

Checks the parsers of `JBIG2/SegmentData.lean` (T.88 7.4.2–7.4.7, 7.4.13 / B.2, colour
palette): field values and byte order from hand-built bytes, the exact header size (reader
position afterwards), the number of AT pixels for every flag combination (symbol dictionary
4 / 1 / 0 plus refinement 2 / 0; text refinement 2 / 0; generic 4 / 1 / 0 / 12 extended;
refinement 2 / 0), signed AT bytes and SBDSOFFSET, reserved-bit and undefined-value
rejection with their error details, EXTTEMPLATE with MMR or GBTEMPLATE ≠ 0, COLEXTFLAG and the
colour palette segment → `unsupported`, the producer quirks that must stay accepted
(042_22, 042_11), truncation with offsets, every flags value against its encoder
(exhaustive over 8 and 16 bits), and the data headers of every coded segment of T.88 Annex
H.1 (`annex-h.jbig2` from jbig2dec, bytes copied inline).
-/

namespace JBIG2.Tests.SegmentData

open JBIG2

/-- Runs one named check, printing a line on failure; returns 1 on failure, 0 on success. -/
def expect (name : String) (ok : Bool) : IO Nat := do
  if ok then return 0
  IO.eprintln s!"  FAIL segmentdata: {name}"
  return 1

/-- The value of a successful parse, if any. -/
def val? {ε α β : Type} : Except ε (α × β) → Option α
  | .ok (v, _) => some v
  | .error _ => none

/-- The error of an `Except`, if any (`Except` has no `BEq` instance). -/
def err? {ε α : Type} : Except ε α → Option ε
  | .ok _ => none
  | .error e => some e

/-- The reader position after a successful parse, if any. -/
def posAfter? {ε α : Type} : Except ε (α × Reader) → Option Nat
  | .ok (_, r) => some r.pos
  | .error _ => none

/-- A reader over a byte list. -/
def rdr (l : List UInt8) (st : Stage := .segment) : Reader := Reader.ofByteArray (pack l) st

/-- An AT pixel. -/
def px (x y : Int) : ATPixel := { x, y }

/-- A 17-byte region information field: width 256, height 32, x 5, y 7, the given flags. -/
def regionBytes (flags : UInt8 := 0) : List UInt8 :=
  [0, 0, 1, 0, 0, 0, 0, 0x20, 0, 0, 0, 5, 0, 0, 0, 7, flags]

/-- The region information that `regionBytes 0` encodes. -/
def regionVal : RegionInfo := { width := 256, height := 32, x := 5, y := 7, op := .or }

/-- Big-endian 16-bit bytes. -/
def b16 (v : Nat) : List UInt8 := [UInt8.ofNat (v / 256), UInt8.ofNat v]

/-! ## Symbol dictionary -/

/-- Symbol dictionary headers (7.4.2.1). -/
def runSymbolDict : IO Nat := do
  let mut f := 0
  let counts : List UInt8 := [0, 0, 0, 3, 0, 1, 0, 0]
  -- arithmetic, SDTEMPLATE 0: 4 AT pixels
  let ok0 := parseSymbolDictHeader (rdr ([0, 0] ++ [3, 0xFF, 0xFD, 0xFF, 2, 0xFE, 0xFE, 0xFE] ++
    counts ++ [0xAA]))
  f := f + (← expect "sd template 0 fields" ((val? ok0).map (fun h =>
    (h.flags.huff, h.flags.template, h.atPixels, h.refAtPixels, h.numExSyms, h.numNewSyms)) ==
    some (false, 0, [px 3 (-1), px (-3) (-1), px 2 (-2), px (-2) (-2)], [], 3, 65536)))
  f := f + (← expect "sd template 0 size 18" (posAfter? ok0 == some 18))
  -- arithmetic, SDTEMPLATE 1 with SDREFAGG and SDRTEMPLATE 0: 1 AT + 2 refinement AT
  let ok1 := parseSymbolDictHeader (rdr ([0x04, 0x02, 0x7F, 0x80, 0xFF, 0xFF, 0x01, 0x80] ++
    counts))
  f := f + (← expect "sd refagg fields" ((val? ok1).map (fun h =>
    (h.flags.refAgg, h.flags.template, h.flags.rTemplate, h.atPixels, h.refAtPixels)) ==
    some (true, 1, 0, [px 127 (-128)], [px (-1) (-1), px 1 (-128)])))
  f := f + (← expect "sd refagg size 16" (posAfter? ok1 == some 16))
  -- SDRTEMPLATE 1 with SDREFAGG: no refinement AT
  f := f + (← expect "sd refagg rtemplate 1 size 12"
    (posAfter? (parseSymbolDictHeader (rdr ([0x18, 0x02, 0x02, 0xFF] ++ counts))) == some 12))
  -- Huffman: no AT at all, every Huffman field
  let okH := parseSymbolDictHeader (rdr ([0x03, 0xFD] ++ counts))
  f := f + (← expect "sd huffman fields" ((val? okH).map (·.flags) == some
    { huff := true, refAgg := false, huffDH := 3, huffDW := 3, huffBMSize := true,
      huffAggInst := true, ctxUsed := true, ctxRetained := true, template := 0,
      rTemplate := 0 }))
  f := f + (← expect "sd huffman size 10" (posAfter? okH == some 10))
  -- quirk 042_22: SDRTEMPLATE = 1 with SDREFAGG = 0 is kept (left to 5.6)
  f := f + (← expect "sd 042_22 quirk accepted"
    ((val? (parseSymbolDictHeader (rdr ([0x10, 0x00, 3, 0xFF, 0xFD, 0xFF, 2, 0xFE, 0xFE, 0xFE] ++
      counts)))).map (·.flags.rTemplate) == some 1))
  -- reserved bits 13–15
  for v in [0x2000, 0x4000, 0x8000, 0xE001] do
    f := f + (← expect s!"sd reserved {v}"
      (err? (parseSymbolDictHeader (rdr (b16 v ++ counts))) == some (Error.malformed .segment 0 v 1)))
  -- SDHUFFDH = 2, SDHUFFDW = 2
  for v in [0x0009, 0x0021, 0x0008] do
    f := f + (← expect s!"sd selector 2 {v}"
      (err? (parseSymbolDictHeader (rdr (b16 v ++ counts))) == some (Error.malformed .segment 0 v 2)))
  -- truncation: inside the AT pixels, inside the counts, empty
  f := f + (← expect "sd truncated AT"
    (err? (parseSymbolDictHeader (rdr [0, 0, 3, 0xFF, 0xFD, 0xFF, 2])) ==
      some (Error.truncated .segment 7 1 0)))
  f := f + (← expect "sd truncated counts"
    (err? (parseSymbolDictHeader (rdr ([0, 1] ++ counts.take 6))) ==
      some (Error.truncated .segment 6 4 2)))
  f := f + (← expect "sd empty"
    (err? (parseSymbolDictHeader (rdr [] .symbolDict)) == some (Error.truncated .symbolDict 0 2 0)))
  return f

/-! ## Text region -/

/-- Text region headers (7.4.3.1). -/
def runText : IO Nat := do
  let mut f := 0
  let n : List UInt8 := [0, 0, 1, 0]
  -- arithmetic, no refinement: flags only
  let ok0 := parseTextRegionHeader (rdr (regionBytes ++ [0x00, 0x00] ++ n ++ [0xAA]))
  f := f + (← expect "text plain" ((val? ok0).map (fun h =>
    (h.region, h.huffFlags, h.refAtPixels, h.numInstances)) == some (regionVal, none, [], 256)))
  f := f + (← expect "text plain size 23" (posAfter? ok0 == some 23))
  -- every flag field: 0b0_11111_1_11_1_11_11_1_1 minus bit 15 (= 0x7FFF)
  f := f + (← expect "text all flags" ((val? (parseTextRegionHeader
    (rdr (regionBytes ++ [0x7F, 0xFE] ++ [1, 2, 3, 4] ++ n)))).map (·.flags) == some
    { huff := false, refine := true, logStrips := 3, refCorner := 3, transposed := true,
      combOp := .xnor, defPixel := true, dsOffset := -1, rTemplate := 0 }))
  -- refinement with SBRTEMPLATE 0: 2 AT pixels, signed
  let okR := parseTextRegionHeader (rdr (regionBytes ++ [0x00, 0x02, 0xFF, 0xFE, 0x05, 0x80] ++ n))
  f := f + (← expect "text refinement AT" ((val? okR).map (·.refAtPixels) ==
    some [px (-1) (-2), px 5 (-128)]))
  f := f + (← expect "text refinement size 27" (posAfter? okR == some 27))
  -- SBRTEMPLATE 1: none
  f := f + (← expect "text rtemplate 1 size 23"
    (posAfter? (parseTextRegionHeader (rdr (regionBytes ++ [0x80, 0x02] ++ n))) == some 23))
  -- SBDSOFFSET: 0x10 → -16, 0x0F → 15; SBCOMBOP AND
  f := f + (← expect "text dsoffset -16"
    ((val? (parseTextRegionHeader (rdr (regionBytes ++ [0x40, 0x80] ++ n)))).map
      (fun h => (h.flags.dsOffset, h.flags.combOp)) == some (-16, .and)))
  f := f + (← expect "text dsoffset 15"
    ((val? (parseTextRegionHeader (rdr (regionBytes ++ [0x3F, 0x00] ++ n)))).map
      (fun h => (h.flags.dsOffset, h.flags.combOp, h.flags.defPixel)) == some (15, .xor, true)))
  -- Huffman with refinement and SBRTEMPLATE 0: Huffman flags then refinement AT
  let okH := parseTextRegionHeader
    (rdr (regionBytes ++ [0x00, 0x03, 0x7F, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF] ++ n ++ [0x42]))
  f := f + (← expect "text huffman flags" ((val? okH).map (·.huffFlags) == some (some
    { fs := 3, ds := 3, dt := 3, rdw := 3, rdh := 3, rdx := 3, rdy := 3, rsize := 1 })))
  f := f + (← expect "text huffman size 29 (stops before the symbol ID table)"
    (posAfter? okH == some 29))
  -- quirk 042_11: SBHUFF, SBREFINE = 0, refinement selectors 1 → accepted
  f := f + (← expect "text 042_11 quirk accepted"
    ((val? (parseTextRegionHeader (rdr (regionBytes ++ [0x00, 0x01, 0x15, 0x40] ++ n)))).map
      (·.huffFlags.map (·.rdy)) == some (some 1)))
  -- Huffman flags: bit 15 and undefined selectors
  f := f + (← expect "text huffman reserved bit 15"
    (err? (parseTextRegionHeader (rdr (regionBytes ++ [0x00, 0x01, 0x80, 0x00] ++ n))) ==
      some (Error.malformed .segment 19 0x8000 1)))
  for v in [0x0002, 0x0080, 0x0200, 0x0800, 0x2000] do
    f := f + (← expect s!"text huffman selector 2 {v}"
      (err? (parseTextRegionHeader (rdr (regionBytes ++ [0x00, 0x01] ++ b16 v ++ n))) ==
        some (Error.malformed .segment 19 v 2)))
  -- SBHUFFDS = 2 and SBHUFFDT = 2 are defined (Tables B.10, B.13)
  f := f + (← expect "text huffman ds/dt 2 accepted"
    ((val? (parseTextRegionHeader (rdr (regionBytes ++ [0x00, 0x01, 0x00, 0x28] ++ n)))).map
      (·.huffFlags.map (fun h => (h.ds, h.dt))) == some (some (2, 2))))
  -- colour: COLEXTFLAG in the region information → unsupported (text stage kept)
  f := f + (← expect "text colour unsupported"
    (err? (parseTextRegionHeader (rdr (regionBytes 0x0C ++ [0, 0] ++ n) .text)) ==
      some (Error.unsupported .text 16 0x0C 4)))
  -- truncation
  f := f + (← expect "text truncated in region info"
    (err? (parseTextRegionHeader (rdr (regionBytes.take 10))) ==
      some (Error.truncated .segment 8 4 2)))
  f := f + (← expect "text truncated in huffman flags"
    (err? (parseTextRegionHeader (rdr (regionBytes ++ [0x00, 0x01, 0x00]))) ==
      some (Error.truncated .segment 19 2 1)))
  f := f + (← expect "text truncated in instances"
    (err? (parseTextRegionHeader (rdr (regionBytes ++ [0x00, 0x00, 0, 0]))) ==
      some (Error.truncated .segment 19 4 2)))
  return f

/-! ## Pattern dictionary and halftone region -/

-- One embedded pixel, two patterns (white and black), one coded cell
-- selecting black. The dictionary is retained until the halftone uses it.
-- Exercise every syntactically defined flags byte in both public decoders.
private def embeddedHalftone (d h : Nat) (opt : DecodeOptions) : Bool :=
  let pats := [Spec.Bitmap.new 1 1 false, Spec.Bitmap.new 1 1 true]
  let pd : PatternDictHeader := ⟨d % 2 == 1, d / 2, 1, 1, 1⟩
  let op := (CombOp.ofNat? (h / 16 % 8)).getD .or
  let fill := h >= 128
  let flags : HalftoneFlags := ⟨h % 2 == 1, h / 2 % 4, h / 8 % 2 == 1, op, fill⟩
  let ht : HalftoneHeader := ⟨⟨1, 1, 0, 0, .or⟩, flags, 1, 1, 0, 0, 256, 0⟩
  let seg (i kind : Nat) (refs body : List UInt8) :=
    be32 i ++ [kind.toUInt8] ++ refs ++ [1] ++ be32 body.length ++ body
  let info := seg 0 48 [0] (be32 1 ++ be32 1 ++ be32 0 ++ be32 0 ++ [0, 0, 0])
  let dict := seg 1 16 [1] (Encode.Halftone.patternDictData pd pats)
  let region := seg 2 22 [0x20, 1] (Encode.Halftone.halftoneData ht pd pats [[1]])
  let data := pack (info ++ dict ++ region)
  let fast := (decodeEmbedded Limits.default none data opt).map Page.toSpec
  let spec := Spec.decodeEmbedded Limits.default none data opt
  let rejected (off v : Nat) :=
    let expected := some (Error.malformed .segment off v 7)
    err? fast == expected && err? spec == expected
  if d % 2 == 1 && d != 1 then rejected (info.length + 11) d
  else if h % 2 == 1 && h % 16 != 1 then rejected (info.length + dict.length + 12 + 17) h
  else
    let pixel := match op with
      | .or | .replace => true
      | .and | .xnor => fill
      | .xor => !fill
    let expected := some (Spec.Bitmap.new 1 1 pixel)
    fast.toOption.map (·.bitmap) == expected && spec.toOption.map (·.bitmap) == expected

/-- Pattern dictionary headers (7.4.4.1). -/
def runPattern : IO Nat := do
  let mut f := 0
  let ok := parsePatternDictHeader (rdr [0x05, 8, 255, 0, 1, 0, 0, 0x11])
  f := f + (← expect "pattern fields" (val? ok == some
    { mmr := true, template := 2, width := 8, height := 255, grayMax := 65536 }))
  f := f + (← expect "pattern size 7" (posAfter? ok == some 7))
  -- Raw 05 round-trips, but segment validation precedes size limits and data reads.
  let body := rdr [0x05, 8, 255, 0, 1, 0, 0] .patternDict
  let expected := some (Error.malformed .patternDict 0 5 7)
  f := f + (← expect "pattern 05 checked before body"
    (err? (decodePatternDictSegment Limits.default body) == expected &&
      err? (Spec.decodePatternDictSegment Limits.default body) == expected))
  for d in List.range 8 do
    f := f + (← expect s!"embedded pattern strict {d}" (embeddedHalftone d 1 .strict))
    f := f + (← expect s!"embedded pattern lenient {d}" (embeddedHalftone d 1 .lenient))
  for v in [0x08, 0x10, 0x80, 0xF8] do
    f := f + (← expect s!"pattern reserved {v}"
      (err? (parsePatternDictHeader (rdr [UInt8.ofNat v, 4, 4, 0, 0, 0, 15])) ==
        some (Error.malformed .segment 0 v 1)))
  f := f + (← expect "pattern width 0"
    (err? (parsePatternDictHeader (rdr [0, 0, 4, 0, 0, 0, 15])) == some (Error.malformed .segment 1 0 6)))
  f := f + (← expect "pattern height 0"
    (err? (parsePatternDictHeader (rdr [0, 4, 0, 0, 0, 0, 15])) == some (Error.malformed .segment 2 0 6)))
  f := f + (← expect "pattern truncated"
    (err? (parsePatternDictHeader (rdr [0, 4, 4, 0, 0])) == some (Error.truncated .segment 3 4 2)))
  return f

/-- The 21 bytes after the region information of a halftone header with flags `fl`:
HGW 8, HGH 9, HGX −2, HGY 0x7FFFFFFF, HRX 0x0400, HRY 0xFFFF. -/
def halftoneTail (fl : UInt8) : List UInt8 :=
  [fl, 0, 0, 0, 8, 0, 0, 0, 9, 0xFF, 0xFF, 0xFF, 0xFE, 0x7F, 0xFF, 0xFF, 0xFF, 4, 0, 0xFF, 0xFF]

/-- Halftone region headers (7.4.5.1). -/
def runHalftone : IO Nat := do
  let mut f := 0
  let ok := parseHalftoneHeader (rdr (regionBytes ++ halftoneTail 0xCB ++ [0xAA]))
  f := f + (← expect "halftone fields" (val? ok == some
    { region := regionVal,
      flags := { mmr := true, template := 1, enableSkip := true, combOp := .replace,
                 defPixel := true },
      gridWidth := 8, gridHeight := 9, gridX := -2, gridY := 2147483647, vecX := 1024,
      vecY := 65535 }))
  f := f + (← expect "halftone size 38" (posAfter? ok == some 38))
  -- Raw CB round-trips. Rejection precedes dictionary inspection and plane reads.
  let body := rdr (regionBytes ++ halftoneTail 0xCB) .halftone
  let pd : PatternDictionary := ⟨default, #[]⟩
  let expected := some (Error.malformed .halftone 17 0xCB 7)
  f := f + (← expect "halftone CB checked before body"
    (err? (decodeHalftoneSegment Limits.default body pd) == expected &&
      err? (Spec.decodeHalftoneSegment Limits.default body pd.toSpec) == expected))
  for h in List.range 256 do
    if h / 16 % 8 < 5 then
      f := f + (← expect s!"embedded halftone strict {h}" (embeddedHalftone 1 h .strict))
      f := f + (← expect s!"embedded halftone lenient {h}" (embeddedHalftone 1 h .lenient))
  for v in [0x50, 0x60, 0x70, 0xF0] do
    f := f + (← expect s!"halftone combop undefined {v}"
      (err? (parseHalftoneHeader (rdr (regionBytes ++ halftoneTail (UInt8.ofNat v)))) ==
        some (Error.malformed .segment 17 v 2)))
  f := f + (← expect "halftone colour unsupported"
    (err? (parseHalftoneHeader (rdr (regionBytes 0x0C ++ halftoneTail 0) .halftone)) ==
      some (Error.unsupported .halftone 16 0x0C 4)))
  f := f + (← expect "halftone truncated in vector"
    (err? (parseHalftoneHeader (rdr ((regionBytes ++ halftoneTail 0).take 37))) ==
      some (Error.truncated .segment 36 2 1)))
  return f

/-! ## Generic and refinement regions -/

-- Every byte, including reserved combinations. Determine the AT extent
-- independently of the parser and require byte-exact reserialization.
private def genericHeaderByte (v : Nat) : Bool :=
  let mmr := v % 2 == 1
  let template := v / 2 % 4
  let active := v == 0x10 || v == 0x18
  let count := if mmr then 0 else if template != 0 then 1 else if active then 12 else 4
  let ats := (List.range count).flatMap fun i => [i.toUInt8, 0xFF]
  let bytes := regionBytes ++ [v.toUInt8] ++ ats
  match parseGenericRegionHeader (rdr (bytes ++ [0xAA])) with
  | .error e => v >= 32 && e == Error.malformed .segment 17 v 1
  | .ok (h, r) =>
    v < 32 && h.flags == ⟨mmr, template, v / 8 % 2 == 1, v >= 16⟩ &&
      h.flags.effectiveExt == active && (Generic.Params.ofHeader h).ext == active &&
      (Encode.File.genericParams h).ext == active && h.atPixels.length == count &&
      r.pos == bytes.length && unknownAtBytes v == ats.length &&
      Encode.serGenericRegionHeader h == bytes

-- Real coded data. Unused EXTTEMPLATE only changes byte 17. Check the
-- recovered pixels, or the exact diagnostic for MMR with a nonzero template.
private def genericFlagDispatch (v : Nat) (unknown : Bool) : Bool :=
  let mmr := v % 2 == 1
  let t := v / 2 % 4
  let ri : RegionInfo := ⟨9, 3, 2, 1, .or⟩
  let flags : GenericFlags := ⟨mmr, t, v / 8 % 2 == 1, false⟩
  let hdr : GenericRegionHeader := ⟨ri, flags, if mmr then [] else [px (if t == 1 then 3 else 2) (-1)]⟩
  let src := Spec.Bitmap.ofFn 9 3 fun x y => (x + 2 * y) % 5 < 2
  let bytes := Encode.File.genericData hdr src unknown
  let changed := bytes.set 17 v.toUInt8
  let withExt := { hdr with flags := { flags with ext := v >= 16 } }
  let r := rdr changed
  let fast := decodeGenericSegment Limits.default r unknown
  let spec := Spec.decodeGenericSegment Limits.default r unknown
  Encode.File.genericData withExt src unknown == changed &&
    if mmr && t != 0 then
      let expected := some (Error.malformed .segment 17 v 7)
      err? fast == expected && err? spec == expected
    else
      fast.toOption.map (fun (info, b) => (info, b.toSpec)) == some (ri, src) &&
        spec.toOption == some (ri, src)

-- One white pixel (V(0)), immediate generic region. The flags are at
-- byte 30 (page info) + 11 (segment header) + 17 (region info).
private def embeddedMMR (v : Nat) (opt : DecodeOptions) : Bool :=
  let seg (i kind : Nat) (data : List UInt8) :=
    be32 i ++ [kind.toUInt8, 0, 1] ++ be32 data.length ++ data
  let fields := be32 1 ++ be32 1 ++ be32 0 ++ be32 0
  let data := pack (seg 0 48 (fields ++ [0, 0, 0]) ++ seg 1 38 (fields ++ [0, v.toUInt8, 0x80]))
  let fast := (decodeEmbedded Limits.default none data opt).map Page.toSpec
  let spec := Spec.decodeEmbedded Limits.default none data opt
  if v / 2 % 4 == 0 then
    let white := some (Spec.Bitmap.new 1 1 false)
    fast.toOption.map (·.bitmap) == white && spec.toOption.map (·.bitmap) == white
  else
    let expected := some (Error.malformed .segment 58 v 7)
    err? fast == expected && err? spec == expected

/-- Generic region headers (7.4.6.1–7.4.6.3). -/
def runGeneric : IO Nat := do
  let mut f := 0
  let at8 : List UInt8 := [3, 0xFF, 0xFD, 0xFF, 2, 0xFE, 0xFE, 0xFE]
  let ok0 := parseGenericRegionHeader (rdr (regionBytes ++ [0x08] ++ at8 ++ [0xAA]))
  f := f + (← expect "generic template 0" (val? ok0 == some
    { region := regionVal, flags := { mmr := false, template := 0, tpgdon := true, ext := false },
      atPixels := [px 3 (-1), px (-3) (-1), px 2 (-2), px (-2) (-2)] }))
  f := f + (← expect "generic template 0 size 26" (posAfter? ok0 == some 26))
  for t in [1, 2, 3] do
    let okT := parseGenericRegionHeader (rdr (regionBytes ++ [UInt8.ofNat (2 * t), 0x02, 0xFF]))
    f := f + (← expect s!"generic template {t}" ((val? okT).map (fun h =>
      (h.flags.template, h.atPixels)) == some (t, [px 2 (-1)])))
    f := f + (← expect s!"generic template {t} size 20" (posAfter? okT == some 20))
  let okM := parseGenericRegionHeader (rdr (regionBytes ++ [0x01, 0xAA]))
  f := f + (← expect "generic mmr no AT" ((val? okM).map (fun h => (h.flags.mmr, h.atPixels)) ==
    some (true, [])))
  f := f + (← expect "generic mmr size 18" (posAfter? okM == some 18))
  -- Preserve raw syntax even for combinations rejected at dispatch.
  f := f + (← expect "generic mmr template 1 kept"
    (posAfter? (parseGenericRegionHeader (rdr (regionBytes ++ [0x03]))) == some 18))
  -- extended template: 12 AT pixels, 24 bytes
  let ext : List UInt8 := (List.range 12).flatMap fun i => [UInt8.ofNat i, 0xFF]
  let okE := parseGenericRegionHeader (rdr (regionBytes ++ [0x10] ++ ext ++ [0xAA]))
  f := f + (← expect "generic extended AT" ((val? okE).map (fun h => (h.flags.ext, h.atPixels)) ==
    some (true, (List.range 12).map fun i => px (i : Nat) (-1))))
  f := f + (← expect "generic extended size 42" (posAfter? okE == some 42))
  f := f + (← expect "generic extended truncated"
    (err? (parseGenericRegionHeader (rdr (regionBytes ++ [0x10] ++ ext.take 23))) ==
      some (Error.truncated .segment 41 1 0)))
  for v in List.range 256 do
    f := f + (← expect s!"generic header flag byte {v}" (genericHeaderByte v))
    if v < 0x20 && v % 2 == 1 then
      f := f + (← expect s!"embedded MMR strict {v}" (embeddedMMR v .strict))
      f := f + (← expect s!"embedded MMR lenient {v}" (embeddedMMR v .lenient))
    if v < 0x20 && (v % 2 == 1 || (0x10 < v && v != 0x18)) then
      for unknown in [false, true] do
        f := f + (← expect s!"generic flags {v} unknown length {unknown}"
          (genericFlagDispatch v unknown))
  -- An invalid header takes precedence over a missing body or row count.
  let shifted := (rdr ([0, 0, 0] ++ regionBytes ++ [0x1F]) .generic).skip 3
  for unknown in [false, true] do
    let expected := some (Error.malformed .generic 20 0x1F 7)
    f := f + (← expect s!"generic flags before body, unknown length {unknown}"
      (err? (shifted.bind fun r => decodeGenericSegment Limits.default r unknown) == expected &&
       err? (shifted.bind fun r => Spec.decodeGenericSegment Limits.default r unknown) == expected))
  for v in [0x20, 0x40, 0x80, 0xE0] do
    f := f + (← expect s!"generic reserved {v}"
      (err? (parseGenericRegionHeader (rdr (regionBytes ++ [UInt8.ofNat v] ++ at8))) ==
        some (Error.malformed .segment 17 v 1)))
  f := f + (← expect "generic colour unsupported"
    (err? (parseGenericRegionHeader (rdr (regionBytes 0x0C ++ [0] ++ at8) .generic)) ==
      some (Error.unsupported .generic 16 0x0C 4)))
  f := f + (← expect "generic truncated flags"
    (err? (parseGenericRegionHeader (rdr regionBytes)) == some (Error.truncated .segment 17 1 0)))
  return f

/-- Generic refinement region headers (7.4.7.1–7.4.7.3). -/
def runRefine : IO Nat := do
  let mut f := 0
  let ok0 := parseRefineRegionHeader (rdr (regionBytes ++ [0x02, 0xFF, 0xFF, 0xFF, 0xFF, 0xAA]))
  f := f + (← expect "refine template 0" (val? ok0 == some
    { region := regionVal, flags := { template := 0, tpgron := true },
      atPixels := [px (-1) (-1), px (-1) (-1)] }))
  f := f + (← expect "refine template 0 size 22" (posAfter? ok0 == some 22))
  let ok1 := parseRefineRegionHeader (rdr (regionBytes ++ [0x01, 0xAA]))
  f := f + (← expect "refine template 1" ((val? ok1).map (fun h => (h.flags, h.atPixels)) ==
    some ({ template := 1, tpgron := false }, [])))
  f := f + (← expect "refine template 1 size 18" (posAfter? ok1 == some 18))
  for v in [0x04, 0x08, 0x80, 0xFC] do
    f := f + (← expect s!"refine reserved {v}"
      (err? (parseRefineRegionHeader (rdr (regionBytes ++ [UInt8.ofNat v, 0, 0, 0, 0]))) ==
        some (Error.malformed .segment 17 v 1)))
  f := f + (← expect "refine truncated AT"
    (err? (parseRefineRegionHeader (rdr (regionBytes ++ [0x00, 0xFF, 0xFF, 0xFF]))) ==
      some (Error.truncated .segment 21 1 0)))
  f := f + (← expect "refine colour unsupported"
    (err? (parseRefineRegionHeader (rdr (regionBytes 0x0C ++ [1]) .refine)) ==
      some (Error.unsupported .refine 16 0x0C 4)))
  return f

/-! ## Code table and colour palette -/

/-- Code table headers (B.2) and the colour palette segment. -/
def runTableAndColour : IO Nat := do
  let mut f := 0
  let ok := parseCodeTableHeader (rdr [0x57, 0xFF, 0xFF, 0xFF, 0xFB, 0, 0, 0, 100, 0xAA])
  f := f + (← expect "table fields" (val? ok == some
    { oob := true, prefixSize := 4, rangeSize := 6, low := -5, high := 100 }))
  f := f + (← expect "table size 9" (posAfter? ok == some 9))
  f := f + (← expect "table HTPS/HTRS 8"
    ((val? (parseCodeTableHeader (rdr [0x7E, 0x80, 0, 0, 0, 0x7F, 0xFF, 0xFF, 0xFF]))) == some
      { oob := false, prefixSize := 8, rangeSize := 8, low := -2147483648, high := 2147483647 }))
  f := f + (← expect "table reserved bit 7"
    (err? (parseCodeTableHeader (rdr [0x80, 0, 0, 0, 0, 0, 0, 0, 1])) ==
      some (Error.malformed .segment 0 0x80 1)))
  f := f + (← expect "table truncated"
    (err? (parseCodeTableHeader (rdr [0x00, 0, 0, 0, 0, 0, 0])) ==
      some (Error.truncated .segment 5 4 2)))
  f := f + (← expect "colour palette unsupported"
    (err? (parseColourPalette (rdr [1, 2, 3])) == some (Error.unsupported .segment 0 54)))
  -- sub-reader: absolute offsets
  let sub := match (rdr ([9, 9, 9] ++ [0x80, 0, 0, 0, 0, 0, 0, 0, 1])).skip 3 with
    | .ok r => r
    | .error _ => rdr []
  f := f + (← expect "table absolute offset"
    (err? (parseCodeTableHeader sub) == some (Error.malformed .segment 3 0x80 1)))
  f := f + (← expect "colour palette absolute offset"
    (err? (parseColourPalette sub) == some (Error.unsupported .segment 3 54)))
  return f

/-! ## Every flags value against its encoder -/

/-- Exhaustive: every flags value that decodes encodes back to itself, and the rejected ones
are exactly the predicted ones. -/
def runExhaustive : IO Nat := do
  let mut bad := 0
  for v in List.range 65536 do
    -- symbol dictionary
    let rejSD := v / 8192 ≠ 0 ∨ v / 4 % 4 = 2 ∨ v / 16 % 4 = 2
    match decodeSymbolDictFlags .segment 0 v with
    | .ok fl => if rejSD ∨ fl.encode ≠ v then bad := bad + 1
    | .error _ => if !rejSD then bad := bad + 1
    -- text flags (total)
    if (decodeTextFlags v).encode ≠ v then bad := bad + 1
    -- text Huffman flags
    let rejTH := v / 32768 ≠ 0 ∨ v % 4 = 2 ∨ v / 64 % 4 = 2 ∨ v / 256 % 4 = 2 ∨
      v / 1024 % 4 = 2 ∨ v / 4096 % 4 = 2
    match decodeTextHuffFlags .segment 0 v with
    | .ok hf => if rejTH ∨ hf.encode ≠ v then bad := bad + 1
    | .error _ => if !rejTH then bad := bad + 1
  for v in List.range 256 do
    match decodeHalftoneFlags .segment 0 v with
    | .ok fl => if fl.encode ≠ v ∨ v / 16 % 8 ≥ 5 then bad := bad + 1
    | .error _ => if v / 16 % 8 < 5 then bad := bad + 1
    let rejG := v / 32 ≠ 0
    match decodeGenericFlags .segment 0 v with
    | .ok fl => if rejG ∨ fl.encode ≠ v then bad := bad + 1
    | .error _ => if !rejG then bad := bad + 1
    match decodeRefineFlags .segment 0 v with
    | .ok fl => if v ≥ 4 ∨ fl.encode ≠ v then bad := bad + 1
    | .error _ => if v < 4 then bad := bad + 1
    match decodePatternFlags .segment 0 v with
    | .ok (m, t) => if v ≥ 8 ∨ m.toNat + 2 * t ≠ v then bad := bad + 1
    | .error _ => if v < 8 then bad := bad + 1
    match decodeCodeTableFlags .segment 0 v with
    | .ok (o, ps, rs) => if v ≥ 128 ∨ o.toNat + 2 * (ps - 1) + 16 * (rs - 1) ≠ v then
        bad := bad + 1
    | .error _ => if v < 128 then bad := bad + 1
  -- signed bytes
  for v in List.range 256 do
    if fromSigned8 (toSigned8 v) ≠ v then bad := bad + 1
  expect s!"exhaustive flags ({bad} mismatches)" (bad == 0)

/-! ## T.88 Annex H.1 (`annex-h.jbig2`) -/

/-- Region information of the Annex H.1 text regions of pages 1–2 (37 × 8 at (4, 1)). -/
def annexTextRegion : List UInt8 :=
  [0, 0, 0, 0x25, 0, 0, 0, 0x08, 0, 0, 0, 0x04, 0, 0, 0, 0x01, 0]

/-- Region information of the Annex H.1 generic regions (54 × 44 at (4, 11)). -/
def annexGenericRegion : List UInt8 :=
  [0, 0, 0, 0x36, 0, 0, 0, 0x2C, 0, 0, 0, 0x04, 0, 0, 0, 0x0B, 0]

/-- Region information of the Annex H.1 halftone regions (32 × 36 at (16, 15)). -/
def annexHalftoneRegion : List UInt8 :=
  [0, 0, 0, 0x20, 0, 0, 0, 0x24, 0, 0, 0, 0x10, 0, 0, 0, 0x0F, 0]

/-- The halftone grid of Annex H.1 after the flags byte: 8 × 9 at (0, 0), vector (4.0, 0). -/
def annexGrid : List UInt8 :=
  [0, 0, 0, 8, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0x04, 0, 0, 0]

/-- The data headers of every coded segment of `annex-h.jbig2` (bytes copied from the file,
each followed by the first byte of the segment's coded data). -/
def runAnnexH : IO Nat := do
  let mut f := 0
  let sdFlags (huff refAgg : Bool) (t rt : Nat) : SymbolDictFlags :=
    { huff, refAgg, huffDH := 0, huffDW := 0, huffBMSize := false, huffAggInst := false,
      ctxUsed := false, ctxRetained := false, template := t, rTemplate := rt }
  -- segment 0 (page 0) and segment 2 (page 1): Huffman symbol dictionaries
  let s0 := parseSymbolDictHeader (rdr [0x00, 0x01, 0, 0, 0, 1, 0, 0, 0, 1, 0xE9])
  f := f + (← expect "H.1 seg 0" (val? s0 == some
    { flags := sdFlags true false 0 0, atPixels := [], refAtPixels := [], numExSyms := 1,
      numNewSyms := 1 } && posAfter? s0 == some 10))
  let s2 := parseSymbolDictHeader (rdr [0x00, 0x01, 0, 0, 0, 2, 0, 0, 0, 2, 0xE5])
  f := f + (← expect "H.1 seg 2" (val? s2 == some
    { flags := sdFlags true false 0 0, atPixels := [], refAtPixels := [], numExSyms := 2,
      numNewSyms := 2 } && posAfter? s2 == some 10))
  -- segment 9 (page 2) and 16 (page 0): arithmetic, SDTEMPLATE 2
  let s9 := parseSymbolDictHeader (rdr [0x08, 0x00, 0x02, 0xFF, 0, 0, 0, 2, 0, 0, 0, 2, 0x4F])
  f := f + (← expect "H.1 seg 9" (val? s9 == some
    { flags := sdFlags false false 2 0, atPixels := [px 2 (-1)], refAtPixels := [],
      numExSyms := 2, numNewSyms := 2 } && posAfter? s9 == some 12))
  let s16 := parseSymbolDictHeader (rdr [0x08, 0x00, 0x02, 0xFF, 0, 0, 0, 1, 0, 0, 0, 1, 0x4F])
  f := f + (← expect "H.1 seg 16" (val? s16 == some
    { flags := sdFlags false false 2 0, atPixels := [px 2 (-1)], refAtPixels := [],
      numExSyms := 1, numNewSyms := 1 } && posAfter? s16 == some 12))
  -- segment 17 (page 3): refinement/aggregation, SDRTEMPLATE 0
  let s17 := parseSymbolDictHeader
    (rdr [0x08, 0x02, 0x02, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0, 0, 0, 3, 0, 0, 0, 2, 0x4F])
  f := f + (← expect "H.1 seg 17" (val? s17 == some
    { flags := sdFlags false true 2 0, atPixels := [px 2 (-1)],
      refAtPixels := [px (-1) (-1), px (-1) (-1)], numExSyms := 3, numNewSyms := 2 } &&
      posAfter? s17 == some 16))
  -- segment 3 (page 1): Huffman text region; stops at the symbol ID table (0x01 0x10 …)
  let tFlags (huff refine : Bool) (ls rc rt : Nat) : TextFlags :=
    { huff, refine, logStrips := ls, refCorner := rc, transposed := false, combOp := .or,
      defPixel := false, dsOffset := 3, rTemplate := rt }
  let tRegion : RegionInfo := { width := 37, height := 8, x := 4, y := 1, op := .or }
  let t3 := parseTextRegionHeader
    (rdr (annexTextRegion ++ [0x0C, 0x09, 0x00, 0x10, 0, 0, 0, 5, 0x01, 0x10]))
  f := f + (← expect "H.1 seg 3" (val? t3 == some
    { region := tRegion, flags := tFlags true false 2 0 0,
      huffFlags := some { fs := 0, ds := 0, dt := 1, rdw := 0, rdh := 0, rdx := 0, rdy := 0,
                          rsize := 0 },
      refAtPixels := [], numInstances := 5 } && posAfter? t3 == some 25))
  -- segment 10 (page 2): arithmetic text region
  let t10 := parseTextRegionHeader (rdr (annexTextRegion ++ [0x0C, 0x08, 0, 0, 0, 5, 0x8D]))
  f := f + (← expect "H.1 seg 10" (val? t10 == some
    { region := tRegion, flags := tFlags false false 2 0 0, huffFlags := none,
      refAtPixels := [], numInstances := 5 } && posAfter? t10 == some 23))
  -- segment 18 (page 3): refinement, TOPLEFT, SBRTEMPLATE 1, one strip
  let t18 := parseTextRegionHeader (rdr ([0, 0, 0, 0x25, 0, 0, 0, 0x08, 0, 0, 0, 0, 0, 0, 0, 0, 0] ++
    [0x8C, 0x12, 0, 0, 0, 4, 0xA9]))
  f := f + (← expect "H.1 seg 18" (val? t18 == some
    { region := { width := 37, height := 8, x := 0, y := 0, op := .or },
      flags := tFlags false true 0 1 1, huffFlags := none, refAtPixels := [],
      numInstances := 4 } && posAfter? t18 == some 23))
  -- segment 4 (page 1): MMR generic region; segment 11 (page 2): template 0, TPGDON
  let gRegion : RegionInfo := { width := 54, height := 44, x := 4, y := 11, op := .or }
  let g4 := parseGenericRegionHeader (rdr (annexGenericRegion ++ [0x01, 0x26]))
  f := f + (← expect "H.1 seg 4" (val? g4 == some
    { region := gRegion, flags := { mmr := true, template := 0, tpgdon := false, ext := false },
      atPixels := [] } && posAfter? g4 == some 18))
  let g11 := parseGenericRegionHeader
    (rdr (annexGenericRegion ++ [0x08, 0x03, 0xFF, 0xFD, 0xFF, 0x02, 0xFE, 0xFE, 0xFE, 0x04]))
  f := f + (← expect "H.1 seg 11" (val? g11 == some
    { region := gRegion, flags := { mmr := false, template := 0, tpgdon := true, ext := false },
      atPixels := [px 3 (-1), px (-3) (-1), px 2 (-2), px (-2) (-2)] } &&
      posAfter? g11 == some 26))
  -- segment 5 (page 1) MMR and 12 (page 2) HDTEMPLATE 3 pattern dictionaries: 4 × 4, GRAYMAX 15
  let p5 := parsePatternDictHeader (rdr [0x01, 0x04, 0x04, 0, 0, 0, 0x0F, 0x20])
  f := f + (← expect "H.1 seg 5" (val? p5 == some
    { mmr := true, template := 0, width := 4, height := 4, grayMax := 15 } && posAfter? p5 == some 7))
  let p12 := parsePatternDictHeader (rdr [0x06, 0x04, 0x04, 0, 0, 0, 0x0F, 0x90])
  f := f + (← expect "H.1 seg 12" (val? p12 == some
    { mmr := false, template := 3, width := 4, height := 4, grayMax := 15 } &&
      posAfter? p12 == some 7))
  -- segment 6 (page 1, HMMR) and 13 (page 2, HTEMPLATE 1) halftone regions
  let hRegion : RegionInfo := { width := 32, height := 36, x := 16, y := 15, op := .or }
  let hdr (mmr : Bool) (t : Nat) : HalftoneHeader :=
    { region := hRegion,
      flags := { mmr, template := t, enableSkip := false, combOp := .or, defPixel := false },
      gridWidth := 8, gridHeight := 9, gridX := 0, gridY := 0, vecX := 1024, vecY := 0 }
  let h6 := parseHalftoneHeader (rdr (annexHalftoneRegion ++ [0x01] ++ annexGrid ++ [0xAA]))
  f := f + (← expect "H.1 seg 6" (val? h6 == some (hdr true 0) && posAfter? h6 == some 38))
  let h13 := parseHalftoneHeader (rdr (annexHalftoneRegion ++ [0x02] ++ annexGrid ++ [0x87]))
  f := f + (← expect "H.1 seg 13" (val? h13 == some (hdr false 1) && posAfter? h13 == some 38))
  return f

/-- Runs every check of this suite; returns the number of failures. -/
def run : IO Nat := do
  return (← runSymbolDict) + (← runText) + (← runPattern) + (← runHalftone) +
    (← runGeneric) + (← runRefine) + (← runTableAndColour) + (← runExhaustive) +
    (← runAnnexH)

end JBIG2.Tests.SegmentData
