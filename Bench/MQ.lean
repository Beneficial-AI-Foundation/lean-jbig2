import JBIG2.MQ
import JBIG2.IntDecode
import JBIG2Spec.MQ
import JBIG2Encode.IntCode

/-!
# MQ and integer decoder throughput benchmark (task 2.9): `lake exe bench-mq`

Plan.md §6 (fixed-width registers, `ByteArray` buffers, measured speed), §8; T.88 Annex E
(the MQ decoder), Annex A (the integer procedures).

**Data.** Two kinds. (a) 2 MB of pseudo-random bytes (splitmix64) in which every `0xFF` is
followed by a byte `≤ 0x7F`: an `0xFF` followed by a byte `> 0x8F` is a marker, after which
the decoder consumes nothing more, so unrestricted random bytes are useless input. On such
data the adaptive decoder follows its own probability model into deep MPS states and
produces many decisions per byte (decisions/s is meaningful, MB/s is low). (b) Streams of
the reference encoder with a controlled `p(LPS)` (2·10⁶ decisions over 16 contexts), and
small `IAx` values (text-region deltas) coded by `JBIG2.Encode.IntCode.encodeInts`: these
give realistic bits per decision. Decision, integer and byte counts are printed, so the rows
are comparable across machines.

**Rows.**

* fast MQ (`JBIG2.MQ.Dec.decode`) alone: on (a) until the segment is consumed, with one
  context, 512 contexts chosen by the last 9 decisions (as `IAx`), 2¹⁶ contexts chosen by
  the last 16 decisions (as a generic region's 16-pixel template); on (b) with
  `p(LPS)` 0.02, 0.1, 0.5 (the count of `1` decisions is checked on every run);
* the fast integer decoders: `IAx` (`JBIG2.IntDecode.decodeIAx`) on random data and on the
  encoder stream; `IAID` (`decodeIAID`) with code lengths 8 and 16;
* for comparison, the executable spec `Spec.MQ.decodeFresh` (lists and `Nat`; `byteAt` is
  linear in the position) and the fast decoder on one small segment.

Each row: median wall time of 5 runs (each timed computation is called through a
`@[noinline]` function and its result is checked, so it runs between the two clock reads);
M decisions/s, MB/s (MB = 10⁶ input bytes consumed).
-/

namespace JBIG2.Bench.MQ

open JBIG2 JBIG2.IntDecode

/-- One splitmix64 step: the output word and the next state. -/
def splitmix (s : UInt64) : UInt64 × UInt64 :=
  let s := s + 0x9E3779B97F4A7C15
  let z := (s ^^^ (s >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  (z ^^^ (z >>> 31), s)

/-- `n` pseudo-random bytes from `seed`; every `0xFF` is followed by a byte `≤ 0x7F` (bit
stuffing, never a marker). -/
def genData (n : Nat) (seed : UInt64) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity n
  let mut s := seed
  let mut prevFF := false
  for _ in [0:n] do
    let (z, s') := splitmix s
    s := s'
    let b := (z >>> 24).toUInt8
    let b := if prevFF then b &&& 0x7F else b
    out := out.push b
    prevFF := b == 0xFF
  return out

/-- Decode until the segment is consumed (or `fuel` runs out), the next context being the
last `bits` decisions (`mask = 2^bits − 1`; `mask = 0`: always context 0). Returns
`(decisions, ones)`. -/
def mqLoop (stop : Nat) (mask : UInt32) : Nat → MQ.Dec → UInt32 → Nat → Nat → Nat × Nat
  | 0, _, _, n, ones => (n, ones)
  | fuel + 1, d, k, n, ones =>
    if d.pos ≥ stop then (n, ones) else
    let (b, d) := d.decode k.toNat
    let k := ((k <<< 1) ||| (if b then 1 else 0)) &&& mask
    mqLoop stop mask fuel d k (n + 1) (if b then ones + 1 else ones)

/-- `k` random `(context, decision)` pairs over `n` contexts: LPS with probability
`p / 1024`, the MPS value fixed per context; also the contexts as bytes and the count of
`1` decisions. -/
def genPairs (n p k : Nat) (seed : UInt64) : List (Nat × Bool) × ByteArray × Nat := Id.run do
  let mut s := seed
  let mut acc : Array (Nat × Bool) := Array.mkEmpty k
  let mut cxs := ByteArray.emptyWithCapacity k
  let mut ones := 0
  for _ in [0:k] do
    let (z, s') := splitmix s
    s := s'
    let cx := (z >>> 40).toNat % n
    let d := ((z &&& 1023).toNat < p) != (cx % 3 == 0)
    acc := acc.push (cx, d)
    cxs := cxs.push cx.toUInt8
    if d then ones := ones + 1
  return (acc.toList, cxs, ones)

/-- Decode one decision per context byte of `cxs` (from index `i`); returns the count of
`1` decisions added to `ones`. -/
def listLoop (cxs : ByteArray) : Nat → Nat → MQ.Dec → Nat → Nat
  | 0, _, _, ones => ones
  | fuel + 1, i, d, ones =>
    if h : i < cxs.size then
      let (b, d) := d.decode (cxs.get i h).toNat
      listLoop cxs fuel (i + 1) d (if b then ones + 1 else ones)
    else ones

/-- Result of one integer run: values, decisions, OOB count, a checksum of the values. -/
structure IntRun where
  /-- Number of integers decoded. -/
  count : Nat
  /-- Number of MQ decisions they took. -/
  decisions : Nat
  /-- Number of OOB results. -/
  oob : Nat
  /-- Sum of the decoded values (as `Int`). -/
  sum : Int
  /-- Input bytes consumed. -/
  bytes : Nat
  deriving BEq

/-- The number of decisions of an `IAx` value of magnitude `m` (Table A.1). -/
@[inline] def iaxDecisions (m : Nat) : Nat :=
  if m ≤ 3 then 4 else if m ≤ 19 then 7 else if m ≤ 83 then 10
  else if m ≤ 339 then 13 else if m ≤ 4435 then 18 else 38

/-- Decode `IAx` values (contexts at `off`) until the segment is consumed or `left`
values are decoded. -/
def iaxLoop (stop off : Nat) : Nat → MQ.Dec → IntRun → IntRun
  | 0, d, r => { r with bytes := d.pos }
  | left + 1, d, r =>
    if d.pos ≥ stop then { r with bytes := d.pos } else
    let (v, d) := decodeIAx d off
    let r := match v with
      | none => { r with count := r.count + 1, decisions := r.decisions + 4, oob := r.oob + 1 }
      | some x => { r with count := r.count + 1, decisions := r.decisions + iaxDecisions x.natAbs,
                           sum := r.sum + x }
    iaxLoop stop off left d r

/-- Decode `IAID` values of code length `len` until the segment is consumed. -/
def iaidLoop (stop len : Nat) : Nat → MQ.Dec → IntRun → IntRun
  | 0, d, r => { r with bytes := d.pos }
  | left + 1, d, r =>
    if d.pos ≥ stop then { r with bytes := d.pos } else
    let (v, d) := decodeIAID d iaidOffset len
    iaidLoop stop len left d
      { r with count := r.count + 1, decisions := r.decisions + len, sum := r.sum + v }

/-- Median of a non-empty list of naturals. -/
def median (xs : List Nat) : Nat :=
  let a := xs.toArray.qsort (· < ·)
  a.getD (a.size / 2) 0

/-- `num / den` with one decimal (integer arithmetic). -/
def fmt1 (num den : Nat) : String :=
  let t := (num * 10 + den / 2) / max den 1
  s!"{t / 10}.{t % 10}"

/-- Calls `f ()` inside an `IO` action that cannot be inlined, so the computation runs
between the clock reads around the call (Gotchas: timing). -/
@[noinline] def force {α : Type} (f : Unit → α) : IO α := pure (f ())

/-- Time `runs` calls of `f r` (the run index `r` keeps the call from being shared); every
result must satisfy `ok`. Returns the median ns and the last result. -/
def timeRuns {α : Type} [Inhabited α] (runs : Nat) (f : Nat → α) (ok : α → Bool) :
    IO (Nat × α) := do
  let mut times : List Nat := []
  let mut last : α := default
  for r in [0:runs] do
    let t0 ← IO.monoNanosNow
    let v ← force fun _ => f r
    let t1 ← IO.monoNanosNow
    unless ok v do throw (IO.userError "benchmark: wrong result")
    times := (t1 - t0) :: times
    last := v
  return (max (median times) 1, last)

instance : Inhabited IntRun := ⟨⟨0, 0, 0, 0, 0⟩⟩

/-- One Markdown row of the MQ table. -/
def mqRow (name : String) (ctxs decisions bytes ns : Nat) : String :=
  s!"| {name} | {ctxs} | {decisions} | {bytes} | {fmt1 ns 1000000} | " ++
    s!"{fmt1 (decisions * 1000) ns} | {fmt1 (bytes * 1000) ns} |"

/-- One Markdown row of the integer table. -/
def intRow (name : String) (r : IntRun) (ns : Nat) : String :=
  s!"| {name} | {r.count} | {r.oob} | {r.decisions} | {r.bytes} | {fmt1 ns 1000000} | " ++
    s!"{fmt1 (r.count * 1000) ns} | {fmt1 (r.decisions * 1000) ns} | {fmt1 (r.bytes * 1000) ns} |"

end JBIG2.Bench.MQ

open JBIG2 JBIG2.IntDecode JBIG2.Bench.MQ in
/-- Builds the data, times the decoders, prints two Markdown tables. -/
def main : IO UInt32 := do
  let runs := 5
  let size := 2 * 1000 * 1000
  let data := genData size 0x2026
  IO.println s!"MQ decoder throughput (median of {runs} runs; MB = 10^6 input bytes; input: {size} pseudo-random bytes without markers)\n"
  IO.println "| decoder, contexts chosen by | contexts | decisions | bytes | ms | M decisions/s | MB/s |"
  IO.println "|---|---|---|---|---|---|---|"
  for (name, n, mask) in [("fast MQ, one context", 1, (0 : UInt32)),
                          ("fast MQ, last 9 decisions (IAx-like)", 512, 511),
                          ("fast MQ, last 16 decisions (generic-region-like)", 65536, 0xFFFF)] do
    let (ns, (dec, _)) ← timeRuns runs
      (fun r => mqLoop data.size mask (64 * size + r)
        (MQ.Dec.init data 0 data.size (MQ.freshContexts n)) 0 0 0)
      (fun (dec, ones) => dec > 0 && ones ≤ dec)
    IO.println (mqRow name n dec size ns)
  -- encoder streams with controlled skew, 16 contexts
  let k := 2000000
  let mut encInfo : List String := []
  for (label, p, seed) in [("0.02", 20, 1), ("0.1", 102, 2), ("0.5", 512, 3)] do
    let (pairs, cxs, ones) := genPairs 16 p k (seed : UInt64)
    let t0 ← IO.monoMsNow
    let enc ← force fun _ => ByteArray.mk (Encode.MQ.encodeFresh 16 pairs).toArray
    let t1 ← IO.monoMsNow
    encInfo := encInfo ++ [s!"p(LPS) {label}: {enc.size} bytes in {t1 - t0} ms"]
    let (ns, _) ← timeRuns runs
      (fun r => listLoop cxs (k + r % 1) 0 (MQ.Dec.init enc 0 enc.size (MQ.freshContexts 16)) 0)
      (fun o => o == ones)
    IO.println (mqRow s!"fast MQ, encoder stream, p(LPS) {label}, random context" 16 k enc.size ns)
  -- spec vs fast on one small segment
  let small := (genData 3000 77).toList
  let smallArr := ByteArray.mk small.toArray
  let (_, (k, _)) ← timeRuns 1 (fun r => mqLoop smallArr.size 0 (1000000 + r)
      (MQ.Dec.init smallArr 0 smallArr.size (MQ.freshContexts 1)) 0 0 0) (fun _ => true)
  let cxs := List.replicate k 0
  let (specNs, specOut) ← timeRuns runs
    (fun r => Spec.MQ.decodeFresh small (1 + r % 1) cxs) (fun o => o.length == k)
  let (fastNs, fastOut) ← timeRuns runs
    (fun r => MQ.decodeFresh smallArr (1 + r % 1) cxs) (fun o => o.length == k)
  unless specOut == fastOut do throw (IO.userError "spec and fast decisions differ")
  IO.println (mqRow "spec `Spec.MQ.decodeFresh` (lists, Nat), one context" 1 k small.length specNs)
  IO.println (mqRow "fast list API `MQ.decodeFresh`, same segment" 1 k small.length fastNs)
  -- integer decoders
  IO.println s!"\nInteger decoder throughput (median of {runs} runs)\n"
  IO.println "| decoder, data | integers | OOB | decisions | bytes | ms | M integers/s | M decisions/s | MB/s |"
  IO.println "|---|---|---|---|---|---|---|---|---|"
  let (ns, r) ← timeRuns runs
    (fun r => iaxLoop data.size IAxKind.iadt.offset (64 * size + r)
      (MQ.Dec.init data 0 data.size (freshIntContexts 0)) default)
    (fun r => r.count > 0)
  IO.println (intRow "IAx, random data" r ns)
  -- encoder stream: small values as in text regions (|v| < 20 mostly, some larger, OOB)
  let k := 100000
  let vals : List (Option Int) := (List.range k).map fun i =>
    let x := (i * 2654435761) % 4096
    if x < 64 then none else if x < 3900 then some ((x % 39 : Nat) - 19 : Int)
    else some ((x * 7 : Nat) : Int)
  let tEnc0 ← IO.monoMsNow
  let enc ← force fun _ => ByteArray.mk (Encode.IntCode.encodeInts vals).toArray
  let tEnc1 ← IO.monoMsNow
  let expectSum := vals.foldl (fun s v => s + v.getD 0) 0
  let expectOob := (vals.filter (·.isNone)).length
  let (ns, r) ← timeRuns runs
    (fun r => iaxLoop enc.size 0 (k + r % 1)
      (MQ.Dec.init enc 0 enc.size (MQ.freshContexts iaxContexts)) default)
    (fun r => r.count == k && r.sum == expectSum && r.oob == expectOob)
  IO.println (intRow "IAx, encoder stream of small values" r ns)
  for len in [8, 16] do
    let (ns, r) ← timeRuns runs
      (fun r => iaidLoop data.size len (64 * size + r)
        (MQ.Dec.init data 0 data.size (freshIntContexts len)) default)
      (fun r => r.count > 0)
    IO.println (intRow s!"IAID, code length {len}, random data" r ns)
  IO.println s!"\nReference encoder (data generation only): {k} IAx values, {enc.size} bytes in {tEnc1 - tEnc0} ms; MQ streams of 2000000 decisions: {String.intercalate "; " encInfo}"
  return 0
