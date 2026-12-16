import JBIG2.IntDecode
import JBIG2Spec.IntCode
import JBIG2Encode.IntCode

/-!
# Tests: arithmetic integer and symbol-ID decoding (task 2.9)

Plan.md §4 (C3), §5.2 "Arithmetic coder and integers"; T.88 Annex A (A.2 `IAx`, Table A.1;
A.3 `IAID`).

Every stream is produced by the reference encoder `JBIG2.Encode.IntCode` and decoded by the
spec (`JBIG2.Spec.IntCode`) and the fast decoders (`JBIG2.IntDecode`):

1. `IAx` at every boundary of Table A.1 (magnitudes 0, 3, 4, 19, 20, 83, 84, 339, 340, 4435,
   4436, the maximum `4436 + 2³² − 1`, their neighbours, both signs) and OOB: the number of
   decisions of each value (the range chosen), and the decoded value, alone and in one stream.
2. `IAID` at code lengths 0 … 16 (every ID up to length 6, sampled IDs above, always `0` and
   `2^len − 1`).
3. Interleaved procedures on one stream: all thirteen `IAx` sets and `IAID` in the shared
   context layout of `JBIG2.IntDecode` (fast) against separate context lists (spec).
4. Random integer streams (values drawn per range, OOB) through both decoders.

The encoder-backed `#guard`s formerly in `JBIG2/IntDecode.lean` are among these checks, so
that the decoder library does not import the encoder.
-/

namespace JBIG2.Tests.IntCode

open JBIG2 JBIG2.IntDecode
open JBIG2.Spec.IntCode (maxMagnitude)

/-- Runs one named check, printing a line on failure; returns 1 on failure, 0 on success. -/
def expect (name : String) (ok : Bool) : IO Nat := do
  if ok then return 0
  IO.eprintln s!"  FAIL intcode: {name}"
  return 1

/-- A list of bytes as a `ByteArray`. -/
def bytesOf (l : List UInt8) : ByteArray := ⟨l.toArray⟩

/-- A 32-bit linear congruential generator. -/
def lcg (x : Nat) : Nat := (x * 1103515245 + 12345) % 2 ^ 32

/-- `k` pseudo-random values `< bound` from `seed`. -/
def randoms (seed bound : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => let s := lcg seed; (s * 65537 + s / 65536) % max bound 1 :: randoms s bound k

/-! ## `IAx` -/

/-- Range boundaries of Table A.1 (each range's first and last magnitude) and neighbours. -/
def boundaries : List Nat :=
  [0, 1, 2, 3, 4, 5, 18, 19, 20, 21, 82, 83, 84, 85, 338, 339, 340, 341, 4434, 4435, 4436,
    4437, 4436 + 2 ^ 31, maxMagnitude - 1, maxMagnitude]

/-- The number of decisions of magnitude `m`: sign, range prefix, value bits (Table A.1). -/
def expectedDecisions (m : Nat) : Nat :=
  if m ≤ 3 then 1 + 1 + 2 else if m ≤ 19 then 1 + 2 + 4 else if m ≤ 83 then 1 + 3 + 6
  else if m ≤ 339 then 1 + 4 + 8 else if m ≤ 4435 then 1 + 5 + 12 else 1 + 5 + 32

/-- Every boundary with both signs (`−0` is OOB, coded as `none`), then OOB. -/
def boundaryValues : List (Option Int) :=
  (boundaries.map fun (m : Nat) => some (m : Int)) ++
  ((boundaries.filter (· ≠ 0)).map fun (m : Nat) => some (-(m : Int))) ++ [none]

/-- Values of the former `IntDecode` guards: boundaries, both signs, OOB. -/
def testValues : List (Option Int) :=
  let ms : List Nat := [0, 1, 3, 4, 19, 20, 83, 84, 339, 340, 4435, 4436, 4437,
    4436 + 2 ^ 31, maxMagnitude - 1, maxMagnitude]
  (ms.map fun (m : Nat) => some (m : Int)) ++
  ((ms.filter (· ≠ 0)).map fun (m : Nat) => some (-(m : Int))) ++ [none, some 0, none, none]

/-- Spec and fast decode of an `IAx` stream of `k` values. -/
def bothInts (data : List UInt8) (k : Nat) : List (Option Int) × List (Option Int) :=
  (Spec.IntCode.decodeIntsFresh data k, decodeIntsFresh (bytesOf data) k)

/-- A value round-trips through the encoder and both decoders. -/
def intsOk (vs : List (Option Int)) : Bool :=
  let (a, b) := bothInts (Encode.IntCode.encodeInts vs) vs.length
  a == vs && b == vs

/-- Random values: a range of Table A.1 (or OOB), a magnitude in it, a sign. -/
def randomValues (seed k : Nat) : List (Option Int) :=
  (randoms seed (2 ^ 40) k).map fun x =>
    let r := x % 7
    if r == 6 then none else
      let (n, off) := Spec.IntCode.ranges.getD r (2, 0)
      let m := off + (x / 8) % 2 ^ n
      if (x / 4) % 2 == 0 then some (m : Int) else if m == 0 then some 0 else some (-(m : Int))

/-! ## `IAID` -/

/-- IDs for code length `len`: all of them up to length 6, else a sample with both ends. -/
def idsFor (len : Nat) : List Nat :=
  if len ≤ 6 then List.range (2 ^ len)
  else [0, 2 ^ len - 1, 1, 2 ^ (len - 1), 2 ^ (len - 1) - 1] ++ randoms (len + 3) (2 ^ len) 40

/-! ## Interleaving: all thirteen `IAx` sets and `IAID` on one stream -/

/-- The thirteen `IAx` kinds in layout order. -/
def kinds : List IAxKind :=
  [.iadh, .iadw, .iaex, .iaai, .iadt, .iafs, .iads, .iait, .iari, .iardw, .iardh, .iardx, .iardy]

/-- Tag `t < 13`: the `IAx` kind `t`; tag 13: `IAID`. -/
def kindOf (t : Nat) : IAxKind := kinds.getD t .iadh

/-- Encode `(tag, value)` items with the layout offsets in one context space. -/
def encodeInterleaved (len : Nat) (items : List (Nat × Option Int)) : List UInt8 :=
  Encode.MQ.encodeFresh (intContextsSize len) (items.flatMap fun (t, v) =>
    if t < 13 then (Encode.IntCode.encodeIAx v).map fun (c, b) => ((kindOf t).offset + c, b)
    else (Encode.IntCode.encodeIAID len ((v.getD 0).toNat)).map fun (c, b) => (iaidOffset + c, b))

/-- Fast side: one `Dec`, the layout offsets; IDs returned as `some id`. -/
def fastInterleave (len : Nat) : List Nat → MQ.Dec → List (Option Int)
  | [], _ => []
  | t :: ts, d =>
    if t < 13 then
      let (v, d) := decodeIAx d (kindOf t).offset
      v :: fastInterleave len ts d
    else
      let (v, d) := decodeIAID d iaidOffset len
      some (v : Int) :: fastInterleave len ts d

/-- Spec side: one state, a separate context list per procedure (index 13 = `IAID`). -/
def specInterleave (len : Nat) :
    List Nat → Spec.MQ.State → Array Spec.MQ.Contexts → List (Option Int)
  | [], _, _ => []
  | t :: ts, s, cs =>
    let c := cs.getD t []
    if t < 13 then
      let (v, s, c) := Spec.IntCode.decodeIAx s c
      v :: specInterleave len ts s (cs.setIfInBounds t c)
    else
      let (v, s, c) := Spec.IntCode.decodeIAID len s c
      some (v : Int) :: specInterleave len ts s (cs.setIfInBounds t c)

/-- Fresh spec context lists: thirteen `IAx` sets, then `IAID`. -/
def specContexts (len : Nat) : Array Spec.MQ.Contexts :=
  (Array.replicate 13 (Spec.MQ.freshContexts 512)).push (Spec.MQ.freshContexts (2 ^ len))

/-- Random interleaved items: tag in `0 … 13`, a value from `pool` or a random ID. -/
def interleavedItems (len seed k : Nat) (pool : List (Option Int)) : List (Nat × Option Int) :=
  (randoms seed (2 ^ 32) k).zipIdx.map fun (x, i) =>
    let t := x % 14
    if t = 13 then (13, some (((x / 14) % 2 ^ len : Nat) : Int))
    else (t, pool.getD ((x / 14 + i) % max pool.length 1) none)

/-- Encode the items and decode them with both sides. -/
def interleaveOk (len : Nat) (items : List (Nat × Option Int)) : Bool × Bool :=
  let data := encodeInterleaved len items
  let tags := items.map (·.1)
  let vals := items.map (·.2)
  (fastInterleave len tags (MQ.Dec.init (bytesOf data) 0 data.length (freshIntContexts len))
      == vals,
   specInterleave len tags (Spec.MQ.initdec data) (specContexts len) == vals)

/-! ## The suite -/

/-- Runs the suite; returns the number of failures. -/
def run : IO Nat := do
  let mut f := 0
  -- (1) IAx at every range boundary: decision count, single values, one stream
  let mut lenFail := 0
  let mut singleFail := 0
  for v in boundaryValues do
    let m := match v with | some x => x.natAbs | none => 0
    if (Encode.IntCode.iaxBits v).length != expectedDecisions m then lenFail := lenFail + 1
    unless intsOk [v] do singleFail := singleFail + 1
  f := f + (← expect s!"IAx decision counts at the boundaries ({lenFail} wrong)" (lenFail == 0))
  f := f + (← expect s!"IAx single values at the boundaries ({singleFail} wrong)" (singleFail == 0))
  f := f + (← expect "IAx all boundaries in one stream" (intsOk boundaryValues))
  f := f + (← expect "IAx OOB alone" (intsOk [none]))
  f := f + (← expect "IAx OOB runs" (intsOk [none, none, some 0, none, some (-1), none]))
  f := f + (← expect "IAx OOB is S=1,V=0"
    (Encode.IntCode.iaxBits none == [true, false, false, false]))
  -- former `IntDecode` guards
  f := f + (← expect "IAx testValues in one stream (fast)"
    (decodeIntsFresh (bytesOf (Encode.IntCode.encodeInts testValues)) testValues.length
      == testValues))
  f := f + (← expect "IAx testValues one by one (fast)" (testValues.all fun v =>
    decodeIntsFresh (bytesOf (Encode.IntCode.encodeInts [v])) 1 == [v]))
  -- (2) IAID at code lengths 0 … 16
  let mut idFail := 0
  for len in List.range 17 do
    let ids := idsFor len
    let data := Encode.IntCode.encodeIds len ids
    let fast := decodeIdsFresh (bytesOf data) len ids.length
    let spec := Spec.IntCode.decodeIdsFresh data len ids.length
    unless fast == ids && spec == ids do
      idFail := idFail + 1
      IO.eprintln s!"  IAID mismatch at len {len} (fast ok {fast == ids}, spec ok {spec == ids})"
  f := f + (← expect s!"IAID code lengths 0..16 ({idFail} wrong)" (idFail == 0))
  -- (3) interleaved: 13 IAx sets + IAID, code lengths 0 … 12 (+16)
  let mut ilFail := 0
  for len in (List.range 13) ++ [16] do
    for seed in List.range 3 do
      let pool := if seed == 0 then testValues else boundaryValues ++ randomValues (seed + len) 30
      let (a, b) := interleaveOk len (interleavedItems len (seed * 101 + len) 60 pool)
      unless a && b do
        ilFail := ilFail + 1
        IO.eprintln s!"  interleave mismatch at len {len} seed {seed} (fast {a}, spec {b})"
  f := f + (← expect s!"interleaved procedures ({ilFail} wrong)" (ilFail == 0))
  -- (4) random integer streams
  let mut rFail := 0
  for seed in List.range 60 do
    unless intsOk (randomValues (seed * 7919 + 1) 50) do rFail := rFail + 1
  f := f + (← expect s!"random IAx streams ({rFail}/60 wrong)" (rFail == 0))
  return f

end JBIG2.Tests.IntCode
