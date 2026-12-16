import JBIG2.Segment

/-!
# Unit tests: segment headers (Plan.md §5.2 "Segments and pages"; T.88 7.2, 7.3; task 1.2)

Hand-built headers for each encoding form of T.88 7.2 (clause numbers from secondary
sources, see `docs/standard.md`): short and long referred-to count forms with their
retention bits, referred-to numbers of 1, 2 and 4 bytes at the boundaries 256/257 and
65536/65537 of the segment number, page association of 1 and 4 bytes, the unknown data
length (allowed for type 38 only), reserved and 2018 segment types; the two segment-header
examples quoted by hayro-jbig2's tests (apparently T.88 7.2.8); truncated inputs (every
prefix), count field values 5 and 6, the referred-to limit; and the first four segment
headers of Annex H.1 (`annex-h.jbig2`, bytes copied inline, so the suite does not depend on
the corpus).
-/

namespace JBIG2.Tests.Segment

open JBIG2

/-- Runs one named check, printing a line on failure; returns 1 on failure, 0 on success. -/
def expect (name : String) (ok : Bool) : IO Nat := do
  if ok then return 0
  IO.eprintln s!"  FAIL segment: {name}"
  return 1

/-- The error of an `Except`, if any (`Except` has no `BEq` instance). -/
def err? {ε α : Type} : Except ε α → Option ε
  | .ok _ => none
  | .error e => some e

/-- Parses a header from a byte list with the given limits; returns header and end
position. -/
def parse (l : List UInt8) (L : Limits := Limits.default) :
    Except Error (SegmentHeader × Nat) :=
  match parseHeader L (Reader.ofByteArray (pack l)) with
  | .ok (h, r) => .ok (h, r.pos)
  | .error e => .error e

/-- Whether parsing `l` gives exactly `h`, ends after all of `l`, and the end position
equals `encodedSize`. -/
def parsesTo (l : List UInt8) (h : SegmentHeader) : Bool :=
  match parse l with
  | .ok (h', p) => h' == h && p == l.length && h.encodedSize == l.length
  | .error _ => false

/-- The 5 short-form retention bits of a count byte. -/
def short5 (b : Nat) : List Bool := (bitsLSB b).take 5

/-- T.88 7.2.8 example 1 as quoted by hayro-jbig2: segment 32, immediate text region,
bit 7 set, three 1-byte references, page 4, 16 bytes of data. -/
def ex1 : List UInt8 := [0, 0, 0, 0x20, 0x86, 0x6B, 0x02, 0x1E, 0x05, 0x04, 0, 0, 0, 0x10]

/-- T.88 7.2.8 example 2 as quoted by hayro-jbig2: segment 564, symbol dictionary, 4-byte
page association, long form with 9 references of 2 bytes. -/
def ex2 : List UInt8 :=
  [0, 0, 0x02, 0x34, 0x40, 0xE0, 0, 0, 0x09, 0x02, 0xFD,
   0x01, 0x00, 0x00, 0x02, 0x00, 0x1E, 0x00, 0x05,
   0x02, 0x00, 0x02, 0x01, 0x02, 0x02, 0x02, 0x03, 0x02, 0x04,
   0, 0, 0x04, 0x01, 0, 0, 0, 0x20]

/-- Header forms: short/long count, 1/2/4-byte references, 1/4-byte page, unknown length. -/
def runForms : IO Nat := do
  let mut f := 0
  f := f + (← expect "example 1 (short form, 1-byte refs, bit 7)" (parsesTo ex1
    { number := 32, type := .immediateText, deferredNonRetain := true, pageAssocLong := false,
      longForm := false, retention := [true, true, false, true, false], referred := [2, 30, 5],
      page := 4, dataLength := some 16 }))
  f := f + (← expect "example 2 (long form, 2-byte refs, 4-byte page)" (parsesTo ex2
    { number := 564, type := .symbolDict, deferredNonRetain := false, pageAssocLong := true,
      longForm := true, retention := bitsLSB 0x02 ++ bitsLSB 0xFD,
      referred := [256, 2, 30, 5, 512, 513, 514, 515, 516], page := 1025,
      dataLength := some 32 }))
  match parse ex2 with
  | .ok (h, _) =>
    f := f + (← expect "example 2 retention accessors"
      (!h.retainSelf && h.retainsReferred 0 && !h.retainsReferred 1 &&
        h.retainsReferred 7 && !h.retainsReferred 8))
  | .error _ => f := f + (← expect "example 2 parses" false)
  -- 4-byte references (segment number 65537), 1-byte page
  f := f + (← expect "4-byte refs at 65537" (parsesTo
    [0, 1, 0, 1, 0x00, 0x20, 0, 1, 0, 0, 0x01, 0, 0, 0, 0]
    { number := 65537, type := .symbolDict, deferredNonRetain := false,
      pageAssocLong := false, longForm := false, retention := short5 0x20,
      referred := [65536], page := 1, dataLength := some 0 }))
  -- width boundaries: 256 → 1 byte, 257 → 2 bytes, 65536 → 2 bytes
  f := f + (← expect "1-byte refs at 256" (parsesTo
    [0, 0, 1, 0, 0x30, 0x20, 0xFF, 1, 0, 0, 0, 0]
    { number := 256, type := .pageInfo, deferredNonRetain := false, pageAssocLong := false,
      longForm := false, retention := short5 0x20, referred := [255], page := 1,
      dataLength := some 0 }))
  f := f + (← expect "2-byte refs at 257" (parsesTo
    [0, 0, 1, 1, 0x30, 0x40, 0x01, 0x00, 0x00, 0x07, 1, 0, 0, 0, 0]
    { number := 257, type := .pageInfo, deferredNonRetain := false, pageAssocLong := false,
      longForm := false, retention := short5 0x40, referred := [256, 7], page := 1,
      dataLength := some 0 }))
  f := f + (← expect "2-byte refs at 65536" (parsesTo
    [0, 1, 0, 0, 0x30, 0x20, 0xFF, 0xFF, 1, 0, 0, 0, 0]
    { number := 65536, type := .pageInfo, deferredNonRetain := false,
      pageAssocLong := false, longForm := false, retention := short5 0x20,
      referred := [65535], page := 1, dataLength := some 0 }))
  -- long form holding a small count (kept: `longForm := true`)
  f := f + (← expect "long form with count 1" (parsesTo
    [0, 0, 0, 5, 0x00, 0xE0, 0, 0, 1, 0x03, 0x04, 2, 0, 0, 0, 9]
    { number := 5, type := .symbolDict, deferredNonRetain := false, pageAssocLong := false,
      longForm := true, retention := bitsLSB 3, referred := [4], page := 2,
      dataLength := some 9 }))
  -- long form with 8 references: ⌈9/8⌉ = 2 retention bytes
  f := f + (← expect "long form with count 8 (2 retention bytes)" (parsesTo
    ([0, 0, 0, 9, 0x00, 0xE0, 0, 0, 8, 0xFF, 0x01] ++ [0, 1, 2, 3, 4, 5, 6, 7] ++
      [1, 0, 0, 0, 0])
    { number := 9, type := .symbolDict, deferredNonRetain := false, pageAssocLong := false,
      longForm := true, retention := bitsLSB 0xFF ++ bitsLSB 1,
      referred := [0, 1, 2, 3, 4, 5, 6, 7], page := 1, dataLength := some 0 }))
  -- 4-byte page association with a small page number (kept: `pageAssocLong := true`)
  f := f + (← expect "4-byte page association" (parsesTo
    [0, 0, 0, 1, 0x72, 0x00, 0, 0, 0, 3, 0, 0, 0, 4]
    { number := 1, type := .endOfStripe, deferredNonRetain := false, pageAssocLong := true,
      longForm := false, retention := short5 0, referred := [], page := 3,
      dataLength := some 4 }))
  -- unknown data length on an immediate generic region
  f := f + (← expect "unknown length, type 38" (parsesTo
    [0, 0, 0, 2, 0x26, 0x00, 1, 0xFF, 0xFF, 0xFF, 0xFF]
    { number := 2, type := .immediateGeneric, deferredNonRetain := false,
      pageAssocLong := false, longForm := false, retention := short5 0, referred := [],
      page := 1, dataLength := none }))
  -- reserved and 2018 types are kept
  f := f + (← expect "reserved type 1 kept" (parsesTo
    [0, 0, 0, 2, 0x01, 0x00, 1, 0, 0, 0, 0]
    { number := 2, type := .reserved 1, deferredNonRetain := false, pageAssocLong := false,
      longForm := false, retention := short5 0, referred := [], page := 1,
      dataLength := some 0 }))
  f := f + (← expect "colour palette type 54" (parsesTo
    [0, 0, 0, 2, 0x36, 0x00, 1, 0, 0, 0, 0]
    { number := 2, type := .colourPalette, deferredNonRetain := false,
      pageAssocLong := false, longForm := false, retention := short5 0, referred := [],
      page := 1, dataLength := some 0 }))
  f := f + (← expect "type codes 0..63 round trip"
    ((List.range 64).all fun n => (SegmentType.ofCode n).toCode == n))
  f := f + (← expect "22 defined types"
    (((List.range 64).filter fun n => (SegmentType.ofCode n).isDefined).length == 22))
  return f

/-- Errors: truncation at every prefix, count field 5/6, unknown length on other types,
the referred-to limit. -/
def runErrors : IO Nat := do
  let mut f := 0
  -- every proper prefix of the two examples is truncated
  for ex in [ex1, ex2] do
    for k in [0:ex.length] do
      let ok := match parse (ex.take k) with
        | .error e => e.kind == .truncated && e.stage == .segment
        | .ok _ => false
      f := f + (← expect s!"prefix {k} of {ex.length} truncated" ok)
  f := f + (← expect "3 bytes: truncated number field"
    (err? (parse [0, 0, 0]) == some (Error.truncated .segment 0 4 3)))
  f := f + (← expect "missing data length: truncated at 10"
    (err? (parse (ex1.take 12)) == some (Error.truncated .segment 10 4 2)))
  f := f + (← expect "long form, retention bytes missing"
    (err? (parse (ex2.take 10)) == some (Error.truncated .segment 10 1 0)))
  -- count field 5 and 6
  f := f + (← expect "count field 5"
    (err? (parse [0, 0, 0, 1, 0, 0xA0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) ==
      some (Error.malformed .segment 5 5)))
  f := f + (← expect "count field 6"
    (err? (parse [0, 0, 0, 1, 0, 0xC1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) ==
      some (Error.malformed .segment 5 6)))
  -- unknown length on a type other than 38 (here 39 and 36)
  f := f + (← expect "unknown length, type 39"
    (err? (parse [0, 0, 0, 2, 0x27, 0x00, 1, 0xFF, 0xFF, 0xFF, 0xFF]) ==
      some (Error.malformed .segment 7 39)))
  f := f + (← expect "unknown length, type 36"
    (err? (parse [0, 0, 0, 2, 0x24, 0x00, 1, 0xFF, 0xFF, 0xFF, 0xFF]) ==
      some (Error.malformed .segment 7 36)))
  -- limits: checked before the retention bytes and references are read
  f := f + (← expect "count 100 over the tight limit (64)"
    (err? (parse [0, 0, 0, 200, 0, 0xE0, 0, 0, 100] Limits.tight) ==
      some (Error.limitExceeded .referredSegments .segment 5 100 64)))
  f := f + (← expect "29-bit count over the default limit"
    (err? (parse [0, 0, 0, 200, 0, 0xFF, 0xFF, 0xFF, 0xFF]) ==
      some (Error.limitExceeded .referredSegments .segment 5 536870911 4096)))
  f := f + (← expect "short form count 4 within a limit of 3"
    (err? (parse [0, 0, 0, 9, 0, 0x80, 1, 2, 3, 4, 1, 0, 0, 0, 0]
      { Limits.default with maxReferredSegments := 3 }) ==
      some (Error.limitExceeded .referredSegments .segment 5 4 3)))
  f := f + (← expect "count exactly at the limit accepted"
    ((parse [0, 0, 0, 9, 0, 0x80, 1, 2, 3, 4, 1, 0, 0, 0, 0]
      { Limits.default with maxReferredSegments := 4 }).toOption.isSome))
  return f

/-- The first four segment headers of Annex H.1 (`annex-h.jbig2` at offsets 13, 48, 78 and
117, after the 13-byte file header; the data parts are left out). -/
def runAnnexH : IO Nat := do
  let mut f := 0
  f := f + (← expect "H.1 segment 0: global symbol dictionary" (parsesTo
    [0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x18]
    { number := 0, type := .symbolDict, deferredNonRetain := false, pageAssocLong := false,
      longForm := false, retention := short5 0x01, referred := [], page := 0,
      dataLength := some 24 }))
  f := f + (← expect "H.1 segment 1: page information" (parsesTo
    [0x00, 0x00, 0x00, 0x01, 0x30, 0x00, 0x01, 0x00, 0x00, 0x00, 0x13]
    { number := 1, type := .pageInfo, deferredNonRetain := false, pageAssocLong := false,
      longForm := false, retention := short5 0, referred := [], page := 1,
      dataLength := some 19 }))
  f := f + (← expect "H.1 segment 2: page symbol dictionary" (parsesTo
    [0x00, 0x00, 0x00, 0x02, 0x00, 0x01, 0x01, 0x00, 0x00, 0x00, 0x1c]
    { number := 2, type := .symbolDict, deferredNonRetain := false, pageAssocLong := false,
      longForm := false, retention := short5 0x01, referred := [], page := 1,
      dataLength := some 28 }))
  f := f + (← expect "H.1 segment 3: immediate lossless text region" (parsesTo
    [0x00, 0x00, 0x00, 0x03, 0x07, 0x42, 0x00, 0x02, 0x01, 0x00, 0x00, 0x00, 0x31]
    { number := 3, type := .immediateLosslessText, deferredNonRetain := false,
      pageAssocLong := false, longForm := false, retention := [false, true, false, false, false],
      referred := [0, 2], page := 1, dataLength := some 49 }))
  -- the segments back to back in one buffer (with the data replaced by zeros)
  let seg0 := [0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x18] ++
    List.replicate 24 (0 : UInt8)
  let seg1 := [0x00, 0x00, 0x00, 0x01, 0x30, 0x00, 0x01, 0x00, 0x00, 0x00, 0x13]
  let r0 := Reader.ofByteArray (pack (seg0 ++ seg1))
  let ok := match parseHeader Limits.default r0 with
    | .ok (h0, r1) => match r1.skip 24 with
      | .ok r2 => match parseHeader Limits.default r2 with
        | .ok (h1, r3) => h0.number == 0 && h1.number == 1 && r1.pos == 11 && r3.pos == 46 &&
            r3.atEnd
        | .error _ => false
      | .error _ => false
    | .error _ => false
  f := f + (← expect "H.1 segments 0 and 1 in sequence" ok)
  return f

/-- Runs every segment-header test; returns the number of failures. -/
def run : IO Nat := do
  return (← runForms) + (← runErrors) + (← runAnnexH)

end JBIG2.Tests.Segment
