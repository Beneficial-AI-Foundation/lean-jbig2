import JBIG2.Bytes

/-!
# Unit tests: byte reader and MSB-first bit reader (Plan.md §5.1; task 1.1)

Checks each byte read at its boundary (exactly enough bytes, one too few), the fields of the
truncation errors (kind, stage, offset, detail numbers), signed 32-bit values at the extremes,
sub-range isolation (`take`, `subReader`: reads stop at the sub-range's end and report
absolute offsets), bit reads across byte boundaries, `peekBits`/`peekBitsPad`, `skipBits`,
`alignToByte` and the return to byte reading, and agreement of `BitReader` with the
`BitList` of `bitsOf` through the generic `BitSource.readBits`.
-/

namespace JBIG2.Tests.Bytes

open JBIG2

/-- Runs one named check, printing a line on failure; returns 1 on failure, 0 on success. -/
def expect (name : String) (ok : Bool) : IO Nat := do
  if ok then return 0
  IO.eprintln s!"  FAIL bytes: {name}"
  return 1

/-- The value of a successful read, if any. -/
def val? {ε α β : Type} : Except ε (α × β) → Option α
  | .ok (v, _) => some v
  | .error _ => none

/-- The error of an `Except`, if any (`Except` has no `BEq` instance). -/
def err? {ε α : Type} : Except ε α → Option ε
  | .ok _ => none
  | .error e => some e

/-- A reader over a byte list. -/
def rdr (l : List UInt8) (st : Stage := .segment) : Reader := Reader.ofByteArray (pack l) st

/-- The position after a successful byte read, if any. -/
def posAfter? {ε α : Type} : Except ε (α × Reader) → Option Nat
  | .ok (_, r) => some r.pos
  | .error _ => none

/-- Byte reads at their boundaries and their truncation errors. -/
def runBytes : IO Nat := do
  let mut f := 0
  let r := rdr [0x12, 0x34, 0x56, 0x78, 0x9A]
  f := f + (← expect "u8" (val? r.u8 == some 0x12))
  f := f + (← expect "u8 advances 1" (posAfter? r.u8 == some 1))
  f := f + (← expect "u16" (val? r.u16 == some 0x1234))
  f := f + (← expect "u32" (val? r.u32 == some 0x12345678))
  f := f + (← expect "u32 advances 4" (posAfter? r.u32 == some 4))
  let r4 := rdr [0xFF, 0xFF, 0xFF, 0xFF]
  f := f + (← expect "u32 max" (val? r4.u32 == some 4294967295))
  f := f + (← expect "i32 -1" (val? r4.i32 == some (-1)))
  f := f + (← expect "i32 min" (val? (rdr [0x80, 0, 0, 0]).i32 == some (-2147483648)))
  f := f + (← expect "i32 max" (val? (rdr [0x7F, 0xFF, 0xFF, 0xFF]).i32 == some 2147483647))
  f := f + (← expect "i32 small" (val? (rdr [0, 0, 0, 5]).i32 == some 5))
  -- exactly enough bytes, then one too few
  f := f + (← expect "u16 on 2 bytes" (val? (rdr [1, 2]).u16 == some 258))
  f := f + (← expect "u16 on 1 byte"
    (err? (rdr [1] .file).u16 == some (Error.truncated .file 0 2 1)))
  f := f + (← expect "u32 on 3 bytes"
    (err? (rdr [1, 2, 3]).u32 == some (Error.truncated .segment 0 4 3)))
  f := f + (← expect "i32 on 3 bytes"
    (err? (rdr [1, 2, 3]).i32 == some (Error.truncated .segment 0 4 3)))
  f := f + (← expect "u8 on empty"
    (err? (rdr []).u8 == some (Error.truncated .segment 0 1 0)))
  -- truncation offset after some progress
  let e := do
    let (_, r1) ← r.u32
    r1.u16
  f := f + (← expect "u16 at offset 4: truncated, offset 4"
    (err? e == some (Error.truncated .segment 4 2 1)))
  f := f + (← expect "truncated kind" ((err? e).map (·.kind) == some .truncated))
  f := f + (← expect "skip ok" ((r.skip 5).toOption.map (·.pos) == some 5))
  f := f + (← expect "skip too far" (err? (r.skip 6) == some (Error.truncated .segment 0 6 5)))
  f := f + (← expect "remaining/atEnd" (r.remaining == 5 && !r.atEnd && (rdr []).atEnd))
  f := f + (← expect "withStage" (err? ((rdr []).withStage .text).u8 ==
    some (Error.truncated .text 0 1 0)))
  return f

/-- Sub-range isolation: a sub-reader stops at its own end and reports absolute offsets; the
parent continues after the sub-range. -/
def runSub : IO Nat := do
  let mut f := 0
  let r := rdr [1, 2, 3, 4, 5, 6, 7]
  let res := do
    let r1 ← r.skip 1
    let (sub, r2) ← r1.take 3
    pure (sub, r2)
  match res with
  | .error _ => f := f + (← expect "take succeeds" false)
  | .ok (sub, r2) =>
    f := f + (← expect "sub range" (sub.pos == 1 && sub.stop == 4 && sub.remaining == 3))
    f := f + (← expect "parent advanced" (r2.pos == 4 && val? r2.u8 == some 5))
    f := f + (← expect "sub u16" (val? sub.u16 == some 0x0203))
    f := f + (← expect "sub u32 refused at absolute offset 1"
      (err? sub.u32 == some (Error.truncated .segment 1 4 3)))
    let tail := do
      let (_, s1) ← sub.u16
      let (_, s2) ← s1.u8
      s2.u8
    f := f + (← expect "sub end: truncated at absolute offset 4"
      (err? tail == some (Error.truncated .segment 4 1 0)))
  f := f + (← expect "take too far" (err? (r.take 8) == some (Error.truncated .segment 0 8 7)))
  f := f + (← expect "take 0" ((r.take 0).toOption.map (fun p => p.1.remaining) == some 0))
  f := f + (← expect "subReader does not advance"
    ((r.subReader 2).toOption.map (fun s => (s.pos, s.stop)) == some (0, 2)))
  return f

/-- A bit reader over a byte list. -/
def brd (l : List UInt8) : BitReader := BitReader.ofByteArray (pack l)

/-- Reads `ks` bit fields in sequence; the values, or the first error. -/
def readFields (b : BitReader) : List Nat → Except Error (List Nat × BitReader)
  | [] => .ok ([], b)
  | k :: ks => do
    let (v, b1) ← b.readBits k
    let (vs, b2) ← readFields b1 ks
    pure (v :: vs, b2)

/-- Bit reads: order, byte boundaries, peeks, skips, alignment, errors, and agreement with
the bit-list source. -/
def runBits : IO Nat := do
  let mut f := 0
  let b := brd [0b10110010, 0b01111111, 0x00]
  f := f + (← expect "bitsOf MSB first" (bitsOf (pack [0b10110010]) ==
    [true, false, true, true, false, false, true, false]))
  f := f + (← expect "readBit first = MSB" (val? b.readBit == some true))
  f := f + (← expect "fields 3,5,4,4 across boundary"
    (val? (readFields b [3, 5, 4, 4]) == some [0b101, 0b10010, 0b0111, 0b1111]))
  f := f + (← expect "12 bits across boundary" (val? (b.readBits 12) == some 0b101100100111))
  f := f + (← expect "24 bits" (val? (b.readBits 24) == some 0xB27F00))
  f := f + (← expect "0 bits" (val? (b.readBits 0) == some 0))
  f := f + (← expect "readBits position"
    ((b.readBits 11).toOption.map (fun p => p.2.bitPos) == some 11))
  f := f + (← expect "25 bits: truncated at byte 3"
    (err? (b.readBits 25) == some (Error.truncated .huffman 3)))
  f := f + (← expect "peekBits" ((b.peekBits 4).toOption == some 0b1011))
  f := f + (← expect "peekBits past end" ((err? (b.peekBits 30)).isSome))
  f := f + (← expect "peekBitsPad inside" (b.peekBitsPad 9 == 0b101100100))
  let b22 := (b.skipBits 22).toOption
  f := f + (← expect "skipBits 22" (b22.map (·.bitsLeft) == some 2))
  f := f + (← expect "peekBitsPad past end pads zeros"
    (b22.map (·.peekBitsPad 5) == some 0))
  f := f + (← expect "peekBitsPad past end keeps bits"
    (((brd [0xFF]).skipBits 6).toOption.map (·.peekBitsPad 4) == some 0b1100))
  f := f + (← expect "skipBits too far"
    (err? (b.skipBits 25) == some (Error.truncated .huffman 0 25 24)))
  -- alignment and return to byte reading
  let r := do
    let (_, b1) ← b.readBits 3
    let b2 := b1.alignToByte
    let r := b2.toReader
    pure (b2.bitPos, b2.aligned, r.pos)
  f := f + (← expect "align after 3 bits" (r.toOption == some (8, true, 1)))
  f := f + (← expect "align when aligned is a no-op" (b.alignToByte.bitPos == 0))
  let r8 := do
    let (_, b1) ← b.readBits 8
    pure b1.alignToByte.bitPos
  f := f + (← expect "align after 8 bits stays" (r8.toOption == some 8))
  -- bit reader on a sub-range: stops at the sub-range end
  let sub := do
    let r0 ← (rdr [0xAA, 0xF0, 0x0F]).skip 1
    let (s, _) ← r0.take 1
    pure (BitReader.ofReader s)
  match sub with
  | .error _ => f := f + (← expect "sub bit reader" false)
  | .ok bs =>
    f := f + (← expect "sub bit reader reads its byte" (val? (bs.readBits 8) == some 0xF0))
    f := f + (← expect "sub bit reader stops at its end: offset 2"
      (err? (bs.readBits 9) == some (Error.truncated .huffman 2)))
    f := f + (← expect "sub remBits" (bs.remBits == bitsOf (pack [0xF0])))
  -- generic source: BitReader and BitList agree
  let bl : BitList := { bits := bitsOf (pack [0b10110010, 0b01111111, 0x00]) }
  let ks := [0, 1, 3, 7, 12, 24, 25]
  f := f + (← expect "BitList agrees with BitReader on values"
    (ks.all fun k => val? (b.readBits k) == val? (BitSource.readBits bl k)))
  f := f + (← expect "BitList agrees with BitReader on errors"
    (ks.all fun k => err? (b.readBits k) == err? (BitSource.readBits bl k)))
  f := f + (← expect "remBits = bitsOf" (b.remBits == bitsOf (pack [0b10110010, 0b01111111, 0x00])))
  return f

/-- Runs every check of this suite; the result is the number of failures. -/
def run : IO Nat := do
  return (← runBytes) + (← runSub) + (← runBits)

end JBIG2.Tests.Bytes
