import JBIG2Spec.IntCode
import JBIG2Encode.MQ

/-!
# Reference integer encoders (T.88 Annex A, encoder side)

Plan.md §4 (C3), §5.2 "Arithmetic coder and integers", §5.3 (reference encoder: tests and
proofs only).

These mirror the spec decoders of `JBIG2Spec/IntCode.lean`: the `IAx` procedures (A.2,
Figure A.1, Table A.1) and the `IAID` procedure (A.3). An encoder first computes the
decisions the decoder must read for a value (`iaxBits`, `iaidBits`). It then labels them
with the contexts the decoder reads them in, using `JBIG2.Spec.IntCode.Proc.label` on the
same decision tree (`iaxProc`, `iaidProc`), which carries the `PREV` rule of A.2 step 3. The
resulting `(context, decision)` list goes to the reference MQ encoder
(`JBIG2.Encode.MQ.encodeFresh`). The C3 round trip (task 2.8) is then C1 plus the pure fact
that following the tree along `iaxBits v` returns `v`. The `#guard`s below check that fact
on many values.

As in the spec, the T.88 text was not available. Annex A was read from SerenityOS, jbig2dec
and hayro-jbig2 (`docs/standard.md` §1.2); re-check against the text when it is obtained.

## Encoding choices

Annex A leaves the encoder **no choice** for a value in range. The six ranges of Table A.1
(0–3, 4–19, 20–83, 84–339, 340–4435, 4436–4436 + 2³² − 1) are disjoint, and a range plus its
value bits give each magnitude exactly once. The sign bit `S` is 1 exactly for negative values.
Zero can only be coded as `S = 0` in the first range: the bits `S = 1, V = 0` mean OOB, so
there is no "negative zero". OOB itself has the one encoding `S = 1`, prefix `0`, value bits
`00` (`V = 0` occurs only in the first range).

**Out of range.** A magnitude above `maxMagnitude = 4436 + 2³² − 1` cannot be coded. `iaxBits`
stays total: it uses the last range and keeps only the low 32 bits of `|v| − 4436`, so the
decoder returns a different value. C3 is claimed only for `|v| ≤ maxMagnitude`. Likewise
`iaidBits len id` keeps the low `len` bits of `id`. C3 for `IAID` is claimed for `id < 2^len`.
-/

namespace JBIG2.Encode.IntCode

open JBIG2.Spec.IntCode JBIG2.Encode.MQ

/-- The `n` low bits of `x`, most significant first (the order in which A.2 and A.3 read value
bits). -/
def natBits : Nat → Nat → List Bool
  | 0, _ => []
  | n + 1, x => (x / 2 ^ n % 2 == 1) :: natBits n x

/-- The prefix of Figure A.1 for magnitude `m`: a `1` for every range that is passed over, a
`0` after the selected range unless it is the last one. Also returns the selected
`(value bits, offset)`. A magnitude beyond every range selects the last one. -/
def prefixFor (m : Nat) : List (Nat × Nat) → List Bool × Nat × Nat
  | [] => ([], 0, 0)
  | [(n, off)] => ([], n, off)
  | (n, off) :: r' :: rs =>
    if m < off + 2 ^ n then ([false], n, off)
    else
      let (p, r) := prefixFor m (r' :: rs)
      (true :: p, r)

/-- The decisions the `IAx` decoder reads for `v` (`none` = OOB): the sign bit, the range
prefix, then the value bits `|v| − offset`. Exact for `|v| ≤ maxMagnitude`. -/
def iaxBits : Option Int → List Bool
  | none => [true, false, false, false]
  | some v =>
    let m := v.natAbs
    let (pre, n, off) := prefixFor m ranges
    decide (v < 0) :: pre ++ natBits n (m - off)

/-- **`IAx` encoder.** The `(context, decision)` pairs that code `v` (`none` = OOB) in an `IAx`
procedure's 512 contexts. -/
def encodeIAx (v : Option Int) : List (Nat × Bool) :=
  iaxProc.label (iaxBits v)

/-- The decisions the `IAID` decoder of code length `len` reads for the symbol ID `id`: its
`len` low bits, most significant first. -/
def iaidBits (len id : Nat) : List Bool := natBits len id

/-- **`IAID` encoder.** The `(context, decision)` pairs that code the symbol ID `id` with code
length `len` in the `IAID` procedure's `2^len` contexts. -/
def encodeIAID (len id : Nat) : List (Nat × Bool) :=
  (iaidProc len).label (iaidBits len id)

/-- Code a sequence of integers with one `IAx` procedure from fresh contexts. The result is
terminated with the T.88 `FLUSH` (mirror of `JBIG2.Spec.IntCode.decodeIntsFresh`). -/
def encodeInts (vs : List (Option Int)) : List UInt8 :=
  encodeFresh iaxContexts (vs.flatMap encodeIAx)

/-- Code a sequence of symbol IDs of code length `len` from fresh contexts (mirror of
`JBIG2.Spec.IntCode.decodeIdsFresh`). -/
def encodeIds (len : Nat) (ids : List Nat) : List UInt8 :=
  encodeFresh (2 ^ len) (ids.flatMap (encodeIAID len))

/-! ## Checks -/

/-- Pseudo-random numbers (a 32-bit LCG) for the checks. -/
private def lcg (seed : Nat) : Nat := (seed * 1103515245 + 12345) % 2 ^ 32

/-- `k` pseudo-random values `< bound` from `seed`. -/
private def randoms (seed bound : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => let s := lcg seed; (s * 65537 + s / 65536) % bound :: randoms s bound k

/-- The boundary magnitudes of Table A.1. -/
private def boundaries : List Nat :=
  [0, 1, 2, 3, 4, 5, 19, 20, 21, 83, 84, 85, 339, 340, 341, 4435, 4436, 4437,
    4436 + 2 ^ 31, maxMagnitude - 1, maxMagnitude]

/-- Values in every range: boundaries, both signs, random values per range, and OOB. -/
private def testValues : List (Option Int) :=
  (boundaries.map fun (m : Nat) => some (m : Int)) ++
  (boundaries.filter (· ≠ 0) |>.map fun (m : Nat) => some (-(m : Int))) ++
  (ranges.zipIdx.flatMap fun ((n, off), i) =>
    (randoms (i + 7) (2 ^ n) 6).map fun x =>
      some (if x % 2 = 0 then ((off + x : Nat) : Int) else -((off + x : Nat) : Int))) ++
  [none, none, some 0, none]

/-- The pure decision-level inversion, per value: following the `IAx` tree along the encoder's
decisions consumes them all and returns the value. -/
private def followOk (v : Option Int) : Bool :=
  match iaxProc.follow (iaxBits v) with
  | some (w, []) => w == v
  | _ => false

#guard testValues.length > 60
#guard testValues.all followOk
-- The prefix of each range and the decision count.
#guard (iaxBits (some 0)).length = 4
#guard (iaxBits (some 4)).length = 7
#guard (iaxBits (some (-20))).length = 10
#guard (iaxBits (some 84)).length = 13
#guard (iaxBits (some 340)).length = 18
#guard (iaxBits (some 4436)).length = 38
#guard iaxBits (some 0) = [false, false, false, false]
#guard iaxBits none = [true, false, false, false]
#guard iaxBits (some (-3)) = [true, false, true, true]
#guard iaxBits (some 19) = [false, true, false, true, true, true, true]
-- Contexts: `PREV` starts at 1, then 2 or 3; in the 32-bit range `PREV` reaches bit 8 and
-- keeps it (A.2 step 3).
#guard (encodeIAx (some 0)).map (·.1) = [1, 2, 4, 8]
#guard (encodeIAx none).map (·.1) = [1, 3, 6, 12]
#guard (encodeIAx (some maxMagnitude)).all fun (cx, _) => cx < 512
#guard ((encodeIAx (some maxMagnitude)).map (·.1)).getLast? = some 511
#guard ((encodeIAx (some 4436)).map (·.1)).getLast? = some 256
-- Out-of-range magnitudes wrap in the last range (documented above, no round trip).
#guard iaxProc.follow (iaxBits (some ((maxMagnitude : Int) + 1))) = some (some 4436, [])

-- Round trip through the MQ coder, all values in one stream with one context set.
#guard decodeIntsFresh (encodeInts testValues) testValues.length = testValues
-- Each value alone.
#guard testValues.all fun v => decodeIntsFresh (encodeInts [v]) 1 == [v]
-- Long runs of one range, so the contexts adapt.
#guard (List.range 6).all fun i =>
  let vs := (randoms (i + 100) (2 ^ ((ranges.getD i (2, 0)).1)) 40).map fun x =>
    some (((ranges.getD i (2, 0)).2 + x : Nat) : Int)
  decodeIntsFresh (encodeInts vs) vs.length == vs

-- IAID at code lengths 0 … 8: every ID for lengths ≤ 6, a sample for 7 and 8.
#guard (List.range 9).all fun len =>
  let ids := if len ≤ 6 then List.range (2 ^ len) else randoms (len + 3) (2 ^ len) 50 ++ [0, 2 ^ len - 1]
  ids.all (fun id => (iaidProc len).follow (iaidBits len id) == some (id, [])) &&
  decodeIdsFresh (encodeIds len ids) len ids.length == ids
#guard (encodeIAID 0 0) = []
#guard (encodeIAID 3 5).map (·.1) = [1, 3, 6]
#guard (List.range 9).all fun len =>
  (List.range (2 ^ len)).all fun id => (encodeIAID len id).all fun (cx, _) => cx < 2 ^ len

/-! ### Vectors checked against jbig2dec's algorithm

No published Annex A test stream was found in SerenityOS or hayro-jbig2. Instead, the two byte
strings below (written by this encoder) were decoded outside Lean by an independent Python
transcription of jbig2dec's algorithms. That transcription covers the Annex G
complemented-`C` MQ decoder and the flows of `jbig2_arith_int_decode` and
`jbig2_arith_iaid_decode` (PREV rule `((PREV << 1) & 511) | (PREV & 256) | D`). It returned
the values below. The same transcription decodes the H.2 test sequence correctly. -/

/-- Ten `IAx` values in one stream, as decoded by the jbig2dec-algorithm transcription. -/
private def jbig2decInts : List (Option Int) :=
  [some 0, some (-1), some 7, none, some 100, some (-5000), some 2147488084, some (-339),
    some 3, some 4436]

/-- The bytes that code `jbig2decInts` (T.88 `FLUSH` included). -/
private def jbig2decIntsBytes : List UInt8 :=
  [156, 2, 229, 47, 216, 137, 238, 154, 153, 161, 184, 123, 235, 57, 255, 172]

#guard decodeIntsFresh jbig2decIntsBytes 10 = jbig2decInts
#guard encodeInts jbig2decInts = jbig2decIntsBytes

/-- Six `IAID` symbol IDs at code length 5 and their bytes, as decoded by the transcription. -/
private def jbig2decIds : List Nat := [0, 31, 17, 4, 4, 9]

/-- The bytes that code `jbig2decIds` at code length 5. -/
private def jbig2decIdsBytes : List UInt8 := [161, 72, 24, 153, 255, 172]

#guard decodeIdsFresh jbig2decIdsBytes 5 6 = jbig2decIds
#guard encodeIds 5 jbig2decIds = jbig2decIdsBytes

end JBIG2.Encode.IntCode
