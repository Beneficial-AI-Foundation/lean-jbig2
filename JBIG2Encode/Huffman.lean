import JBIG2Spec.HuffmanTables
import JBIG2Encode.Mmr

/-!
# Reference Huffman encoder (T.88 Annex B; encoder side)

Plan.md §4 (C4: "decoding inverts encoding"), §5.3 (reference encoder: tests and proofs
only). The mirror of the bit-by-bit decoder `JBIG2.Spec.Huffman.decode` (B.4,
`JBIG2Spec/Huffman.lean`) for any coded table produced by B.3 (`assignCodes`).

## Which line codes a value (`offsetFor`)

With `n = RANGELEN` of the line, a line codes `v` with offset `HTOFFSET = o < 2^n`:

* a **normal** or **upper** line: `RANGELOW ≤ v` and `o = v − RANGELOW < 2^n`, so a normal
  line codes `RANGELOW … RANGELOW + 2^n − 1` and an upper line (n = 32) codes
  `RANGELOW … RANGELOW + 2^32 − 1`;
* the **lower** line: `v ≤ RANGELOW` (the lower-line convention of the spec: `RANGELOW` is
  the highest value it codes) and `o = RANGELOW − v < 2^n`, so with n = 32 it codes
  `RANGELOW − (2^32 − 1) … RANGELOW`;
* the **OOB** line codes no value; it codes OOB.

A value beyond an upper or lower line's 32-bit offset has no code (the decoder could never
return it). These are representability bounds. To produce conforming T.88 data, intersect
them with the signed range −2³¹ … 2³¹−1 (B.2) and the individual field restrictions. Use OOB
only where the procedure calls for it. C4 also covers successful codes outside that domain.
See `docs/audit/huff.md` for the caller requirements.

## Encoding (`encode`)

`encode cs v` takes the **first** entry of `cs` that codes `v` (OOB for `v = none`) and
emits its code bits, then the offset in `RANGELEN` bits, most significant bit first
(`codeBits`; nothing for OOB). It is `none` exactly when no entry of `cs` codes `v`
(`encode_eq_none_iff` in `JBIG2Spec/HuffmanRoundTrip.lean`). Lines with `PREFLEN = 0`
have no entry in a coded table and therefore code nothing. `encodeSeq` codes one value per
table (the mirror of `Spec.Huffman.decodeSeq`), `encodeMany` many values with one table,
and `encodeBytes` packs bits into bytes (`JBIG2.Encode.Mmr.packBits`, zero-padded).

## Proved and tested

The round trip (C4, second half) is in `JBIG2Spec/HuffmanRoundTrip.lean`. Here: `#guard`s
that the spec decoder reads back what `encode` writes, on every standard table (B.1–B.15:
every line's boundaries, the lower/upper 32-bit extremes and OOB), on values no line codes,
and on a user table.
-/

namespace JBIG2.Encode.Huffman

open JBIG2 JBIG2.Spec.Huffman

/-- The offset `HTOFFSET` with which line `l` codes the value `v`, or `none` when it does
not code `v` (see the module doc). -/
def offsetFor (l : Line) (v : Int) : Option Nat :=
  match l.kind with
  | .oob => none
  | .lower =>
    if v ≤ l.rangeLow ∧ l.rangeLow - v < (2 : Int) ^ l.rangeLen then some (l.rangeLow - v).toNat
    else none
  | .normal | .upper =>
    if l.rangeLow ≤ v ∧ v - l.rangeLow < (2 : Int) ^ l.rangeLen then some (v - l.rangeLow).toNat
    else none

/-- The bits of entry `e` for `v` (`none` = OOB), when `e`'s line codes it: the code, then
the offset in `RANGELEN` bits, MSB first. -/
def entryBits (v : Option Int) (e : Line × List Bool) : Option (List Bool) :=
  match v with
  | none => if e.1.kind = .oob then some e.2 else none
  | some x => (offsetFor e.1 x).map fun o => e.2 ++ codeBits e.1.rangeLen o

/-- Encodes one value (`none` = OOB) with a coded table: the bits of the first entry that
codes it; `none` when no entry does. -/
def encode (cs : CodedTable) (v : Option Int) : Option (List Bool) :=
  cs.findSome? (entryBits v)

/-- Encodes one value per table, in order (the mirror of `Spec.Huffman.decodeSeq`). -/
def encodeSeq : List (CodedTable × Option Int) → Option (List Bool)
  | [] => some []
  | (cs, v) :: rest =>
    match encode cs v, encodeSeq rest with
    | some b, some r => some (b ++ r)
    | _, _ => none

/-- Encodes many values with one table. -/
def encodeMany (cs : CodedTable) (vs : List (Option Int)) : Option (List Bool) :=
  encodeSeq (vs.map fun v => (cs, v))

/-- Bits packed into bytes, MSB first, the last byte padded with zeros. -/
def encodeBytes (bits : List Bool) : List UInt8 := JBIG2.Encode.Mmr.packBits bits

/-! ## Tests -/

/-- Encode `v` with `cs`, then decode with the spec: `true` when the decoder returns `v`
and exactly the bits `rest` appended after the code. -/
def roundTrips (cs : CodedTable) (v : Option Int) (rest : List Bool := [true, false, true]) :
    Bool :=
  match encode cs v with
  | some b => decode cs (b ++ rest) == some (v, rest)
  | none => false

/-- The values to test on a line: both ends, a value in between, and one past each end. -/
def sampleValues (l : Line) : List Int :=
  match l.kind with
  | .oob => []
  | .lower => [l.rangeLow, l.rangeLow - 1, l.rangeLow - 12345, l.rangeLow - (2 ^ 32 - 1),
      l.rangeLow - 2 ^ 32]
  | _ => [l.rangeLow, l.rangeLow + 2 ^ l.rangeLen / 2, l.rangeLow + (2 ^ l.rangeLen - 1),
      l.rangeLow - 1, l.rangeLow + 2 ^ l.rangeLen]

/-- Whether some coded line codes `v` (the reference for `encode`'s domain). -/
def codable (cs : CodedTable) (v : Int) : Bool :=
  cs.any fun e => (offsetFor e.1 v).isSome

/-- Checks every sample value of every line of a table: a value is encoded iff some line
codes it, and then it round-trips; OOB encodes iff the table has a coded OOB line. -/
def checkTable (t : Table) : Bool :=
  match assignCodes t with
  | none => false
  | some cs =>
    (t.flatMap sampleValues).all (fun v =>
      if codable cs v then roundTrips cs (some v) else encode cs (some v) == none) &&
    (if cs.any (fun e => e.1.kind == .oob) then roundTrips cs none else encode cs none == none)

#guard standardTables.all checkTable
#guard standardTables.length == 15

-- Pseudo-random values over the whole 32-bit range and beyond, every standard table.
/-- A small linear congruential generator for test values. -/
def lcg (s : Nat) : Nat := (s * 1103515245 + 12345) % 2 ^ 31

/-- `n` pseudo-random values in `[-2^33, 2^33)`, mixed with small ones. -/
def randomValues : Nat → Nat → List Int
  | 0, _ => []
  | n + 1, s =>
    let s1 := lcg s
    let s2 := lcg s1
    let big : Int := ((s1 * 4 + s2 % 4 : Nat) : Int) - 2 ^ 32
    let v : Int := if s2 % 3 = 0 then big * 2 else if s2 % 3 = 1 then big else (s1 % 5000 : Nat) - 2500
    v :: randomValues n s2

#guard standardTables.all fun t =>
  match assignCodes t with
  | none => false
  | some cs => (randomValues 200 7).all fun v =>
      if codable cs v then roundTrips cs (some v) else encode cs (some v) == none

-- Exact bits on B.1 (`0` + 4 bits, `10` + 8 bits, `110` + 16 bits, `111` + 32 bits).
#guard encode codedB1 (some 3) == some (bs "00011")
#guard encode codedB1 (some 16) == some (bs "1000000000")
#guard encode codedB1 (some 65808) == some (bs "11100000000000000000000000000000000")
#guard encode codedB1 (some (65808 + 2 ^ 32 - 1)) == some (bs "11111111111111111111111111111111111")
#guard encode codedB1 (some (65808 + 2 ^ 32)) == none
#guard encode codedB1 (some (-1)) == none
#guard encode codedB1 none == none
-- B.2: OOB is `111111`; B.15's lower line codes `-25 − (2^32 − 1)` and nothing below.
#guard encode codedB2 none == some (bs "111111")
#guard encode codedB15 (some (-4294967320)) ==
  some (bs "111111011111111111111111111111111111111")
#guard encode codedB15 (some (-4294967321)) == none
-- B.14 codes −2 … 2 only.
#guard ((List.range 9).map fun (i : Nat) => (encode codedB14 (some ((i : Int) - 4))).isSome) ==
  [false, false, true, true, true, true, true, false, false]

-- jbig2dec's self-test in reverse: 8, 5, OOB, 8 with B.4, B.2, B.2, B.1 packs to
-- `E9 CB F4 00` (25 bits; the last byte holds one bit and seven bits of padding).
#guard (encodeSeq [(codedB4, some 8), (codedB2, some 5), (codedB2, none), (codedB1, some 8)]).map
    encodeBytes == some [0xE9, 0xCB, 0xF4, 0x00]
#guard (encodeSeq [(codedB4, some 8), (codedB2, some 5), (codedB2, none), (codedB1, some 8)]).bind
    (decodeSeq [codedB4, codedB2, codedB2, codedB1]) == some [some 8, some 5, none, some 8]

/-- A user table (as B.2 builds one): HTLOW = −10, HTHIGH = 40, PREFLEN/RANGELEN chosen by
hand, a lower, an upper and an OOB line, and a `PREFLEN = 0` line that gets no code. -/
def userTable : Table := [
  ⟨2, 3, -10, .normal⟩, ⟨3, 0, -2, .normal⟩, ⟨2, 1, -1, .normal⟩, ⟨3, 5, 1, .normal⟩,
  ⟨4, 3, 33, .normal⟩, ⟨0, 4, 41, .normal⟩, ⟨5, 32, -11, .lower⟩, ⟨6, 32, 41, .upper⟩,
  ⟨6, 0, 0, .oob⟩]

#guard checkTable userTable
#guard match assignCodes userTable with
  | some cs => (encodeMany cs ([some (-10), some 40, none, some (-11), some 41, some 0,
      some (-3), some (2 ^ 31)] : List (Option Int))).bind (decodeSeq (List.replicate 8 cs)) ==
      some [some (-10), some 40, none, some (-11), some 41, some 0, some (-3), some (2 ^ 31)]
  | none => false
-- The `PREFLEN = 0` line codes nothing; 41 comes from the upper line.
#guard match assignCodes userTable with
  | some cs => (encode cs (some 41)).map List.length == some 38
  | none => false

end JBIG2.Encode.Huffman
