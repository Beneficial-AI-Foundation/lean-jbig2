import JBIG2.Region
import JBIG2.PageInfo

/-!
# Unit tests: region information, page information and control segments (task 1.4)

Checks the parsers of `JBIG2/Region.lean` and `JBIG2/PageInfo.lean` (T.88 7.4.1, 7.4.8–7.4.12,
7.4.14): field values and byte order, every combination operator, reserved-bit and colour
rejection, page flag bits, striping, unknown page height, `Limits` (side, area, unknown
height), exact data lengths, truncation errors with their offsets, profile counts, extension
types (comments, optional, necessary), and the page information segments of T.88 Annex H.1
(`annex-h.jbig2` from jbig2dec, bytes copied inline).
-/

namespace JBIG2.Tests.Region

open JBIG2

/-- Runs one named check, printing a line on failure; returns 1 on failure, 0 on success. -/
def expect (name : String) (ok : Bool) : IO Nat := do
  if ok then return 0
  IO.eprintln s!"  FAIL region: {name}"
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

/-- A 17-byte region information field with the given flags byte. -/
def regionBytes (flags : UInt8) : List UInt8 :=
  [0, 0, 1, 0, 0, 0, 0, 0x20, 0, 0, 0, 5, 0xFF, 0xFF, 0xFF, 0xFE, flags]

/-- Region segment information field (7.4.1). -/
def runRegion : IO Nat := do
  let mut f := 0
  let ok := parseRegionInfo (rdr (regionBytes 0 ++ [0xAA]))
  f := f + (← expect "region fields" (val? ok == some
    { width := 256, height := 32, x := 5, y := 4294967294, op := .or }))
  f := f + (← expect "region consumes 17" (posAfter? ok == some 17))
  let ops : List (UInt8 × CombOp) :=
    [(0, .or), (1, .and), (2, .xor), (3, .xnor), (4, .replace)]
  for (b, op) in ops do
    f := f + (← expect s!"region op {b}"
      ((val? (parseRegionInfo (rdr (regionBytes b)))).map (·.op) == some op))
  for b in [5, 6, 7] do
    f := f + (← expect s!"region op {b} undefined"
      (err? (parseRegionInfo (rdr (regionBytes (UInt8.ofNat b)))) ==
        some (Error.malformed .segment 16 b 2)))
  for b in [0x10, 0x20, 0x40, 0x80, 0xF0, 0x14] do
    f := f + (← expect s!"region reserved {b}"
      (err? (parseRegionInfo (rdr (regionBytes (UInt8.ofNat b)))) ==
        some (Error.malformed .segment 16 b 1)))
  f := f + (← expect "region COLEXTFLAG + REPLACE unsupported"
    (err? (parseRegionInfo (rdr (regionBytes 0x0C) .generic)) ==
      some (Error.unsupported .generic 16 0x0C 4)))
  f := f + (← expect "region COLEXTFLAG + OR malformed"
    (err? (parseRegionInfo (rdr (regionBytes 0x08))) == some (Error.malformed .segment 16 8 3)))
  f := f + (← expect "region truncated in flags"
    (err? (parseRegionInfo (rdr ((regionBytes 0).take 16))) ==
      some (Error.truncated .segment 16 1 0)))
  f := f + (← expect "region truncated in y"
    (err? (parseRegionInfo (rdr ((regionBytes 0).take 14))) ==
      some (Error.truncated .segment 12 4 2)))
  f := f + (← expect "region empty"
    (err? (parseRegionInfo (rdr [])) == some (Error.truncated .segment 0 4 0)))
  -- a sub-reader: absolute offsets
  let big := rdr ([9, 9, 9] ++ regionBytes 0x30)
  let e := do
    let (_, r1) ← big.take 3
    let (sub, _) ← r1.take 17
    parseRegionInfo sub
  f := f + (← expect "region in sub-reader: absolute offset"
    (err? e == some (Error.malformed .segment 19 0x30 1)))
  -- CombOp codes
  f := f + (← expect "CombOp round trip"
    ([CombOp.or, .and, .xor, .xnor, .replace].all fun c => CombOp.ofNat? c.toNat == some c))
  f := f + (← expect "CombOp.ofNat? 5" (CombOp.ofNat? 5 == none))
  -- the shared size check
  let L := Limits.tight
  f := f + (← expect "bitmap size ok" ((checkBitmapSize L 4096 1024 .generic).toBool))
  f := f + (← expect "bitmap side"
    (err? (checkBitmapSize L 4097 1 .generic 7) ==
      some (Error.limitExceeded .pageSide .generic 7 4097 4096)))
  f := f + (← expect "bitmap height"
    (err? (checkBitmapSize L 1 4097 .generic) ==
      some (Error.limitExceeded .pageSide .generic 0 4097 4096)))
  f := f + (← expect "bitmap area"
    (err? (checkBitmapSize L 4096 1025 .generic) ==
      some (Error.limitExceeded .pageArea .generic 0 (4096 * 1025) (1 <<< 22))))
  return f

/-- Page information data with the given height bytes, flags and striping. -/
def pageBytes (h : List UInt8) (flags : UInt8) (s0 s1 : UInt8) : List UInt8 :=
  [0, 0, 0, 0x40] ++ h ++ [0, 0, 0x0B, 0x8A, 0, 0, 0x0B, 0x8B, flags, s0, s1]

/-- Page flags with every bit 0. -/
def flagsZero : PageFlags :=
  { lossless := false, refinements := false, defaultPixel := false, defaultOp := .or,
    auxBuffers := false, opOverride := false }

/-- Page flags `0x7F`: bits 0–6 set (default operator XNOR). -/
def flagsAll : PageFlags :=
  { lossless := true, refinements := true, defaultPixel := true, defaultOp := .xnor,
    auxBuffers := true, opOverride := true }

/-- The page information of T.88 Annex H.1, page 1 (`annex-h.jbig2` segment 1): 64 × 56,
resolutions unknown, eventually lossless, not striped. -/
def annexHPage1 : PageInfo :=
  { width := 64, height := 56, xRes := 0, yRes := 0, flags := { flagsZero with lossless := true },
    striped := false, maxStripe := 0 }

/-- Page information (7.4.8), including Annex H.1. -/
def runPage : IO Nat := do
  let mut f := 0
  let L := Limits.default
  -- Annex H.1, segment 1 (page 1, 64 × 56) and segment 15 (page 3, 37 × 8)
  let h1 : List UInt8 := [0, 0, 0, 0x40, 0, 0, 0, 0x38, 0, 0, 0, 0, 0, 0, 0, 0, 0x01, 0, 0]
  let h3 : List UInt8 := [0, 0, 0, 0x25, 0, 0, 0, 0x08, 0, 0, 0, 0, 0, 0, 0, 0, 0x01, 0, 0]
  f := f + (← expect "annex H page 1" (val? (parsePageInfo L (rdr h1)) == some annexHPage1))
  f := f + (← expect "annex H page 1 consumes 19" (posAfter? (parsePageInfo L (rdr h1)) == some 19))
  f := f + (← expect "annex H page 3" ((val? (parsePageInfo L (rdr h3))).map
    (fun p => (p.width, p.height, p.height?)) == some (37, 8, some 8)))
  -- every flag bit
  let fl (b : UInt8) := (val? (parsePageInfo L (rdr (pageBytes [0, 0, 0, 1] b 0 0)))).map (·.flags)
  f := f + (← expect "flags 0" (fl 0 == some flagsZero))
  f := f + (← expect "flags 0x7F" (fl 0x7F == some flagsAll))
  f := f + (← expect "flag bit 1" ((fl 0x02).map (·.refinements) == some true))
  f := f + (← expect "flag bit 2" ((fl 0x04).map (·.defaultPixel) == some true))
  f := f + (← expect "default op AND" ((fl 0x08).map (·.defaultOp) == some .and))
  f := f + (← expect "default op XOR" ((fl 0x10).map (·.defaultOp) == some .xor))
  f := f + (← expect "flag bit 5" ((fl 0x20).map (·.auxBuffers) == some true))
  f := f + (← expect "flag bit 6" ((fl 0x40).map (·.opOverride) == some true))
  f := f + (← expect "flag bit 7 (colour) unsupported"
    (err? (parsePageInfo L (rdr (pageBytes [0, 0, 0, 1] 0x81 0 0) .page)) ==
      some (Error.unsupported .page 16 0x81)))
  -- resolutions and striping
  let pS := val? (parsePageInfo L (rdr (pageBytes [0, 0, 0, 1] 0 0x80 0x10)))
  f := f + (← expect "resolutions" (pS.map (fun p => (p.xRes, p.yRes)) == some (2954, 2955)))
  f := f + (← expect "striped, max 16"
    (pS.map (fun p => (p.striped, p.maxStripe)) == some (true, 16)))
  f := f + (← expect "max stripe 0x7FFF"
    ((val? (parsePageInfo L (rdr (pageBytes [0, 0, 0, 1] 0 0xFF 0xFF)))).map
      (fun p => (p.striped, p.maxStripe)) == some (true, 32767)))
  f := f + (← expect "unstriped with stripe bits"
    ((val? (parsePageInfo L (rdr (pageBytes [0, 0, 0, 1] 0 0x00 0x05)))).map
      (fun p => (p.striped, p.maxStripe)) == some (false, 5)))
  -- unknown height
  let unk := [0xFF, 0xFF, 0xFF, 0xFF]
  f := f + (← expect "unknown height, striped"
    ((val? (parsePageInfo L (rdr (pageBytes unk 0 0x80 0x40)))).map
      (fun p => (p.height, p.height?)) == some (4294967295, none)))
  f := f + (← expect "unknown height, not striped: malformed"
    (err? (parsePageInfo L (rdr (pageBytes unk 0 0x00 0x40))) ==
      some (Error.malformed .segment 17 0x40 1)))
  f := f + (← expect "height 0xFFFFFFFE is known: limit"
    (err? (parsePageInfo L (rdr (pageBytes [0xFF, 0xFF, 0xFF, 0xFE] 0 0x80 0x40))) ==
      some (Error.limitExceeded .pageSide .segment 0 4294967294 L.maxPageSide)))
  -- limits
  let T := Limits.tight
  let wide (w : List UInt8) (hb : List UInt8) : List UInt8 :=
    w ++ hb ++ [0, 0, 0, 0, 0, 0, 0, 0, 0, 0x80, 0x10]
  f := f + (← expect "tight: 4096 × 1024 ok"
    ((parsePageInfo T (rdr (wide [0, 0, 0x10, 0] [0, 0, 4, 0]))).toBool))
  f := f + (← expect "tight: width 4097"
    (err? (parsePageInfo T (rdr (wide [0, 0, 0x10, 1] [0, 0, 0, 1]))) ==
      some (Error.limitExceeded .pageSide .segment 0 4097 4096)))
  f := f + (← expect "tight: area 4096 × 1025"
    (err? (parsePageInfo T (rdr (wide [0, 0, 0x10, 0] [0, 0, 4, 1]))) ==
      some (Error.limitExceeded .pageArea .segment 0 (4096 * 1025) (1 <<< 22))))
  f := f + (← expect "tight: unknown height, width 4096 ok"
    ((parsePageInfo T (rdr (wide [0, 0, 0x10, 0] unk))).toBool))
  f := f + (← expect "tight: unknown height, width 4097"
    (err? (parsePageInfo T (rdr (wide [0, 0, 0x10, 1] unk))) ==
      some (Error.limitExceeded .pageSide .segment 0 4097 4096)))
  f := f + (← expect "default: width 2^32 - 1"
    (err? (parsePageInfo L (rdr (wide [0xFF, 0xFF, 0xFF, 0xFF] [0, 0, 0, 1]))) ==
      some (Error.limitExceeded .pageSide .segment 0 4294967295 L.maxPageSide)))
  -- lengths
  f := f + (← expect "page 20 bytes: malformed"
    (err? (parsePageInfo L (rdr (h1 ++ [0]))) == some (Error.malformed .segment 19 1)))
  f := f + (← expect "page 18 bytes: truncated"
    (err? (parsePageInfo L (rdr (h1.take 18))) == some (Error.truncated .segment 17 2 1)))
  f := f + (← expect "page 16 bytes: truncated in flags"
    (err? (parsePageInfo L (rdr (h1.take 16))) == some (Error.truncated .segment 16 1 0)))
  f := f + (← expect "page empty"
    (err? (parsePageInfo L (rdr [])) == some (Error.truncated .segment 0 4 0)))
  return f

/-- End of stripe, end of page, end of file (7.4.9–7.4.11). -/
def runEnds : IO Nat := do
  let mut f := 0
  f := f + (← expect "end of stripe" (val? (parseEndOfStripe (rdr [0, 0, 1, 2])) ==
    some { endRow := 258 }))
  f := f + (← expect "end of stripe max" (val? (parseEndOfStripe (rdr [0xFF, 0xFF, 0xFF, 0xFF])) ==
    some { endRow := 4294967295 }))
  f := f + (← expect "end of stripe consumes 4" (posAfter? (parseEndOfStripe (rdr [0, 0, 1, 2])) ==
    some 4))
  f := f + (← expect "end of stripe 3 bytes"
    (err? (parseEndOfStripe (rdr [0, 0, 1])) == some (Error.truncated .segment 0 4 3)))
  f := f + (← expect "end of stripe 5 bytes"
    (err? (parseEndOfStripe (rdr [0, 0, 1, 2, 3] .page)) == some (Error.malformed .page 4 1)))
  f := f + (← expect "end of page empty" ((parseEndOfPage (rdr [])).toBool))
  f := f + (← expect "end of page nonempty"
    (err? (parseEndOfPage (rdr [0, 0])) == some (Error.malformed .segment 0 2)))
  f := f + (← expect "end of file empty" ((parseEndOfFile (rdr [] .file)).toBool))
  f := f + (← expect "end of file nonempty"
    (err? (parseEndOfFile (rdr [7] .file)) == some (Error.malformed .file 0 1)))
  return f

/-- Profiles (7.4.12) and extensions (7.4.14, 7.4.15). -/
def runProfilesExt : IO Nat := do
  let mut f := 0
  let p2 : List UInt8 := [0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0x2A]
  f := f + (← expect "profiles 2" (val? (parseProfiles (rdr p2)) == some { profiles := [1, 42] }))
  f := f + (← expect "profiles consume all" (posAfter? (parseProfiles (rdr p2)) == some 12))
  f := f + (← expect "profiles 0" (val? (parseProfiles (rdr [0, 0, 0, 0])) ==
    some { profiles := [] }))
  f := f + (← expect "profiles short"
    (err? (parseProfiles (rdr (p2.take 11))) == some (Error.truncated .segment 4 8 7)))
  f := f + (← expect "profiles huge count (no allocation)"
    (err? (parseProfiles (rdr [0xFF, 0xFF, 0xFF, 0xFF, 0, 0, 0, 1])) ==
      some (Error.truncated .segment 4 (4 * 4294967295) 4)))
  f := f + (← expect "profiles trailing"
    (err? (parseProfiles (rdr (p2 ++ [0]))) == some (Error.malformed .segment 12 9 8)))
  f := f + (← expect "profiles no count"
    (err? (parseProfiles (rdr [0, 0])) == some (Error.truncated .segment 0 4 2)))
  -- Fully supplied counts exercise the loop, unlike the short-input guard.
  -- Repeated and high-bit IDs check the complete sequence after reversal.
  for n in [1, 257, 4097] do
    let ids := (List.range n).map fun i =>
      if i % 5 == 0 then 0xFFFFFFFF else i * 0x010203 % 0x100000000
    let input := rdr (be32 n ++ ids.flatMap be32)
    let ok := match parseProfiles input with
      | .ok (p, r) => p.profiles == ids && r.pos == 4 + 4 * n && r.atEnd
      | .error _ => false
    f := f + (← expect s!"profiles fully supplied {n} IDs in order" ok)
  -- Direct reads can fail after a prefix even though parseProfiles checks
  -- the count first. Keep the precise offset, stage and remaining length.
  f := f + (← expect "u32 list late truncation"
    (err? (readU32s (rdr (be32 1 ++ be32 2 ++ [3, 4]) .page) 3) ==
      some (Error.truncated .page 8 4 2)))
  let sub := readU32s (rdr (be32 0x80000001 ++ [9])) 1
  f := f + (← expect "u32 list leaves the suffix"
    (val? sub == some [0x80000001] && posAfter? sub == some 4))
  -- extensions
  let comment : List UInt8 := [0x20, 0, 0, 0] ++ "Key".toUTF8.data.toList ++ [0] ++
    "Value".toUTF8.data.toList ++ [0, 0]
  f := f + (← expect "single-byte comment skipped"
    (val? (parseExtension (rdr comment)) == some { type := 0x20000000 }))
  f := f + (← expect "comment consumes all"
    (posAfter? (parseExtension (rdr comment)) == some comment.length))
  f := f + (← expect "multi-byte comment skipped"
    (val? (parseExtension (rdr [0x20, 0, 0, 2, 0, 0x41, 0, 0, 0, 0x42, 0, 0, 0, 0])) ==
      some { type := 0x20000002 }))
  f := f + (← expect "unknown optional skipped"
    (val? (parseExtension (rdr [0x7F, 0xFF, 0xFF, 0xFF, 1, 2, 3])) ==
      some { type := 0x7FFFFFFF }))
  f := f + (← expect "unknown necessary unsupported"
    (err? (parseExtension (rdr [0xA0, 0, 0, 1, 1, 2])) ==
      some (Error.unsupported .segment 0 0xA0000001)))
  f := f + (← expect "necessary without bit 29 unsupported"
    (err? (parseExtension (rdr [0x80, 0, 0, 0])) == some (Error.unsupported .segment 0 0x80000000)))
  f := f + (← expect "extension type only" (posAfter? (parseExtension (rdr [0, 0, 0, 3])) == some 4))
  f := f + (← expect "extension truncated"
    (err? (parseExtension (rdr [0x20, 0])) == some (Error.truncated .segment 0 4 2)))
  let e : Extension := { type := 0xE0000005 }
  f := f + (← expect "extension bits" (e.necessary && e.dependent && !e.known &&
    !({ type := 0x20000000 } : Extension).necessary))
  return f

/-- Runs every check of this suite; returns the number of failures. -/
def run : IO Nat := do
  return (← runRegion) + (← runPage) + (← runEnds) + (← runProfilesExt)

end JBIG2.Tests.Region
