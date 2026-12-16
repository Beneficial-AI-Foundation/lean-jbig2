import JBIG2.MQ
import JBIG2Spec.MQ
import JBIG2Encode.MQ

/-!
# Tests: MQ arithmetic decoder — known answer, round trips, fast vs spec (task 2.9)

Plan.md §4 (C1, C2), §5.2 "Arithmetic coder and integers", §8; T.88 Annex E (E.3, the
decoder), Annex H.2 (test sequence).

1. **Known answer**: the T.88 Annex H.2 test sequence (`Spec.MQ.t88Encoded`, 256 decisions in
   one context) decodes to `Spec.MQ.t88Data` through the spec and the fast decoder, from a
   segment inside a larger buffer, and the reference encoder reproduces the coded bytes.
2. **Random round trips** (`N` cases): a deterministic splitmix64 generator draws a length
   (mostly 1–64 decisions, some up to 2048), a context count (1, 2, 3, 19, 64, 512 or 4096),
   context indices (uniform, or skewed to a few hot contexts, sometimes past the end — those
   read as state 0 and are never written) and a decision model (uniform, or `p(LPS)` from
   `1/1024` to `1/2`). Each sequence is encoded with `Encode.MQ.encodeFresh` (T.88 `FLUSH`,
   with `0xFF 0xAC`) or, one case in four, the bare `Encode.MQ.encodeAll`, and decoded with
   `Spec.MQ.decodeFresh` and the fast `JBIG2.MQ.decodeFresh`; both must return the input.
   `N` = `JBIG2_MQ_ROUNDTRIPS` if set, else 2000 (the M2 run uses 10⁶).
3. **Lockstep fast vs spec** on random byte streams (uniform, `0xFF`-heavy, markers, short,
   empty, inside a larger buffer) with 1, 2, 19, 512, 8192 and 2¹⁶ contexts: after every
   decision the decision, `C`, `A`, `CT`, the byte pointer and the context just used agree;
   at the end every context agrees. Sizes stay small: `Spec.MQ.byteAt` is linear in the
   position and `Spec.MQ.Contexts` is a list.
-/

namespace JBIG2.Tests.MQ

open JBIG2

/-- Runs one named check, printing a line on failure; returns 1 on failure, 0 on success. -/
def expect (name : String) (ok : Bool) : IO Nat := do
  if ok then return 0
  IO.eprintln s!"  FAIL mq: {name}"
  return 1

/-- Default number of random round trips for `lake exe tests`. -/
def defaultN : Nat := 2000

/-- A list of bytes as a `ByteArray`. -/
def bytesOf (l : List UInt8) : ByteArray := ⟨l.toArray⟩

/-- One splitmix64 step: the output word and the next state. -/
def splitmix (s : UInt64) : UInt64 × UInt64 :=
  let s := s + 0x9E3779B97F4A7C15
  let z := (s ^^^ (s >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  (z ^^^ (z >>> 31), s)

/-- A pseudo-random value below `m` (`m > 0`; modulo bias irrelevant) and the next state. -/
def below (s : UInt64) (m : Nat) : Nat × UInt64 :=
  let (z, s) := splitmix s
  ((z >>> 11).toNat % max m 1, s)

/-! ## Round trips -/

/-- `p(LPS)` values (out of 1024) for skewed decisions. -/
def skews : List Nat := [1, 4, 20, 51, 102, 205, 307, 410, 512]

/-- Small context counts used by the round trips. -/
def counts : List Nat := [1, 2, 3, 19]

/-- One random round-trip case. -/
structure Case where
  /-- Number of contexts (reset, E.3.7). -/
  n : Nat
  /-- The coded `(context, decision)` pairs. -/
  pairs : List (Nat × Bool)
  /-- Use the bare T.800 `FLUSH` (no `0xFF 0xAC`). -/
  bare : Bool
  /-- Short description for failure reports. -/
  desc : String

/-- Draw `k` pairs: context from `cxOf`, decision = LPS with probability `pOf cx / 1024`,
the preferred value given by `pref`. -/
def genPairs (cxOf : UInt64 → Nat × UInt64) (pOf : Nat → Nat) (pref : Nat → Bool) :
    Nat → UInt64 → List (Nat × Bool) → List (Nat × Bool) × UInt64
  | 0, s, acc => (acc.reverse, s)
  | k + 1, s, acc =>
    let (cx, s) := cxOf s
    let (r, s) := below s 1024
    genPairs cxOf pOf pref k s ((cx, (r < pOf cx) != pref cx) :: acc)

/-- Draw one random case from generator state `s`. -/
def genCase (s : UInt64) : Case × UInt64 :=
  let (lsel, s) := below s 100
  let (len, s) := if lsel < 96 then below s 64 else below s 2048
  let len := len + 1
  let (ni, s) := below s 64
  -- mostly few contexts; 64 and 512 (an `IAx` set) often, 4096 one case in 64 (the spec
  -- contexts are a list, so a large count costs time linear in the index per decision)
  let n := if ni < 40 then counts.getD (ni % 4) 1 else if ni < 48 then 64
    else if ni < 63 then 512 else 4096
  let (cmode, s) := below s 4
  let (oor, s) := below s 8
  let cxOf (t : UInt64) : Nat × UInt64 :=
    let (r, t) := below t 1000
    let (x, t) := below t n
    if oor == 0 && r < 30 then (n + r % 5, t)          -- past the end: state 0, never written
    else if cmode == 0 && r < 700 then (x % 3, t)       -- a few hot contexts adapt deep
    else (x, t)
  let (dsel, s) := below s 4
  let (pi, s) := below s skews.length
  let p := skews.getD pi 512
  let (seedP, s) := splitmix s
  let pOf (cx : Nat) : Nat := match dsel with
    | 0 => 512
    | 1 => p
    | 2 => skews.getD ((cx + seedP.toNat) % skews.length) 512
    | _ => if cx % 2 == 0 then 512 else p
  let pref (cx : Nat) : Bool := (seedP >>> (cx % 64).toUInt64) &&& 1 == 1
  let (pairs, s) := genPairs cxOf pOf pref len s []
  let (b, s) := below s 4
  ({ n, pairs, bare := b == 0,
     desc := s!"len {len} n {n} cmode {cmode} oor {oor == 0} dsel {dsel} p {p} bare {b == 0}" },
   s)

/-- Encode a case and decode it with the spec and the fast decoder:
`(spec ok, fast ok, coded length)`. -/
def check (c : Case) : Bool × Bool × Nat :=
  let enc := if c.bare then Encode.MQ.encodeAll (List.replicate c.n 0) c.pairs
    else Encode.MQ.encodeFresh c.n c.pairs
  let cxs := c.pairs.map (·.1)
  let ds := c.pairs.map (·.2)
  (Spec.MQ.decodeFresh enc c.n cxs == ds, MQ.decodeFresh (bytesOf enc) c.n cxs == ds,
   enc.length)

/-- Number of random round trips: `JBIG2_MQ_ROUNDTRIPS` if set to a number, else
`defaultN`. -/
def numTrips : IO Nat := do
  match ← IO.getEnv "JBIG2_MQ_ROUNDTRIPS" with
  | some v => return v.trimAscii.toString.toNat?.getD defaultN
  | none => return defaultN

/-! ## Lockstep -/

/-- A deterministic linear congruential generator (state → next state). -/
def lcg (x : Nat) : Nat := (x * 1103515245 + 12345) % 2147483648

/-- `n` pseudo-random values below `m` from `seed`, and the final seed. -/
def randoms (seed n m : Nat) : List Nat × Nat :=
  let (xs, s) := (List.range n).foldl (fun (acc : List Nat × Nat) _ =>
    let x := lcg acc.2; (x / 65536 % m :: acc.1, x)) ([], seed)
  (xs.reverse, s)

/-- Pseudo-random segment of `n` bytes, distribution `mode`: 0 uniform; 1 half `0xFF`;
2 `0xFF` followed by markers (`0x90…0xFF`) or stuffed bytes; 3 only `0x00`, `0xFF`, `0x7F`,
`0x80`, `0x8F`, `0x90`. -/
def genBytes (mode seed n : Nat) : List UInt8 × Nat :=
  let (xs, s) := randoms seed (2 * n) 65536
  let rec go : List Nat → List UInt8
    | x :: y :: rest =>
      let b : Nat :=
        match mode with
        | 0 => x % 256
        | 1 => if x % 2 = 0 then 0xFF else y % 256
        | 2 => if x % 3 = 0 then 0xFF else if x % 3 = 1 then 0x90 + y % 0x70 else y % 0x90
        | _ => [0x00, 0xFF, 0x7F, 0x80, 0x8F, 0x90].getD (x % 6) 0
      b.toUInt8 :: go rest
    | _ => []
  (go xs, s)

/-- Pseudo-random context sequence of length `k` for `n` contexts: mostly uniform below `n`,
skewed to three hot contexts in `mode` 1, a few indices past the end in `mode` 2. -/
def genCxs (mode n seed k : Nat) : List Nat × Nat :=
  let (xs, s) := randoms seed k 1000
  let (ys, s) := randoms s k 65536
  ((xs.zip ys).map fun (x, y) =>
    match mode with
    | 1 => if x < 700 then y % (min n 3) else y % n
    | 2 => if x < 30 then n + x % 3 else y % n
    | _ => y % n, s)

/-- The spec state of a packed context byte agrees with `st`. -/
def cxAgrees (b : UInt8) (st : Spec.MQ.CxState) : Bool :=
  b.toNat / 2 == st.index && (b.toNat % 2 == 1) == st.mps

/-- Registers agree (`pos` relative to the segment start). -/
def regsAgree (start : Nat) (d : MQ.Dec) (s : Spec.MQ.State) : Bool :=
  d.c.toNat == s.C && d.a.toNat == s.A && d.ct.toNat == s.CT && d.pos ≥ start &&
    d.pos - start == s.pos

/-- Every context agrees (one pass over both). -/
def allCxAgree (cx : ByteArray) (sc : Spec.MQ.Contexts) : Bool :=
  cx.size == sc.length && (cx.toList.zip sc).all fun (b, st) => cxAgrees b st

/-- Lockstep comparison of the fast decoder on `buf[start, start + seg.length)` with
`Spec.MQ` on `seg`, `n` fresh contexts, context list `cxs`: after each decision the decision,
the registers and the context just used; at the end all contexts. -/
def lockstep (buf : ByteArray) (start : Nat) (seg : List UInt8) (n : Nat) (cxs : List Nat) :
    Bool :=
  let d0 := MQ.Dec.init buf start (start + seg.length) (MQ.freshContexts n)
  let s0 := Spec.MQ.initdec seg
  let c0 := Spec.MQ.freshContexts n
  let rec go : List Nat → MQ.Dec → Spec.MQ.State → Spec.MQ.Contexts → Bool
    | [], d, _, sc => allCxAgree d.cx sc
    | cx :: rest, d, s, sc =>
      let (b, d) := d.decode cx
      let (b', s, sc) := Spec.MQ.decode s sc cx
      if b == b' && regsAgree start d s && cxAgrees (MQ.ctxGet d.cx cx) (sc.get cx) then
        go rest d s sc
      else false
  regsAgree start d0 s0 && go cxs d0 s0 c0

/-! ## The suite -/

/-- Known-answer checks (T.88 H.2). -/
def runKnown : IO Nat := do
  let mut f := 0
  let bits := Spec.MQ.bitsOf Spec.MQ.t88Data
  let t88 := Spec.MQ.t88Encoded
  f := f + (← expect "H.2: spec decodes" (Spec.MQ.decodeFresh t88 1 (List.replicate 256 0) == bits))
  f := f + (← expect "H.2: fast decodes"
    (MQ.decodeFresh (bytesOf t88) 1 (List.replicate 256 0) == bits))
  f := f + (← expect "H.2: fast decodes from a reader inside a larger buffer"
    (((MQ.Dec.init (bytesOf ([0xAB, 0xFF, 0xD9] ++ t88 ++ [0x00, 0xFF])) 3 (3 + t88.length)
      (MQ.freshContexts 1)).decodeList (List.replicate 256 0)).1 == bits))
  f := f + (← expect "H.2: lockstep fast vs spec" (lockstep (bytesOf t88) 0 t88 1 (List.replicate 256 0)))
  f := f + (← expect "H.2: lockstep with 2^16 contexts, context 65535"
    (lockstep (bytesOf t88) 0 t88 65536 (List.replicate 256 65535)))
  let pairs := bits.map (0, ·)
  f := f + (← expect "H.2: encoder reproduces the coded bytes" (Encode.MQ.encodeFresh 1 pairs == t88))
  f := f + (← expect "H.2: bare FLUSH = coded bytes without FF AC"
    (Encode.MQ.encodeAll [0] pairs ++ [0xFF, 0xAC] == t88))
  -- fixed round trips: empty, single decisions, long runs, out-of-range contexts only
  let fixed : List (String × Nat × List (Nat × Bool)) :=
    [ ("empty", 1, []), ("one MPS", 1, [(0, false)]), ("one LPS", 1, [(0, true)]),
      ("10000 MPS", 1, List.replicate 10000 (0, false)),
      ("4096 LPS", 1, List.replicate 4096 (0, true)),
      ("alternating 19 contexts", 19, (List.range 4096).map fun i => (i % 19, i % 3 == 0)),
      ("out of range only", 4, (List.range 500).map fun i => (4 + i % 5, i % 7 == 0)),
      ("no contexts", 0, (List.range 300).map fun i => (i % 4, i % 2 == 0)),
      ("2^16 contexts", 65536, (List.range 300).map fun i => (i * 40503 % 65536, i % 5 == 0)) ]
  for (name, n, ps) in fixed do
    let (a, b, _) := check { n, pairs := ps, bare := false, desc := name }
    f := f + (← expect s!"fixed round trip: {name}" (a && b))
  return f

/-- Random round trips (`JBIG2_MQ_ROUNDTRIPS`). -/
def runRoundTrips : IO Nat := do
  let n ← numTrips
  let mut s : UInt64 := 0x2026_1216
  let mut specFail := 0
  let mut fastFail := 0
  let mut ok := 0
  let mut decisions := 0
  let mut bytes := 0
  let t0 ← IO.monoMsNow
  for _ in [0:n] do
    let (c, s') := genCase s
    s := s'
    let (a, b, len) := check c
    decisions := decisions + c.pairs.length
    bytes := bytes + len
    if a && b then ok := ok + 1
    if !a then specFail := specFail + 1
    if !b then fastFail := fastFail + 1
    if (!a || !b) && specFail + fastFail ≤ 5 then
      IO.eprintln s!"  mismatch (spec ok {a}, fast ok {b}): {c.desc}"
  let t1 ← IO.monoMsNow
  IO.println s!"  mq round trips: {ok}/{n} ok ({decisions} decisions, {bytes} coded bytes, {t1 - t0} ms)"
  let mut f := 0
  f := f + (← expect s!"random round trips, spec decoder ({specFail} failures)" (specFail == 0))
  f := f + (← expect s!"random round trips, fast decoder ({fastFail} failures)" (fastFail == 0))
  return f

/-- Lockstep on random streams. -/
def runLockstep : IO Nat := do
  let mut f := 0
  -- edge segments, several context counts
  let edge : List (List UInt8) :=
    [[], [0x00], [0xFF], [0x7F], [0xFF, 0xFF], [0xFF, 0x8F], [0xFF, 0x90], [0xFF, 0x00],
     [0xFF, 0x7F, 0xFF, 0x7F], [0x00, 0x00, 0x00], List.replicate 8 0xFF, [0xFF, 0xAC],
     [0x12, 0xFF, 0x91, 0x34]]
  let mut edgeFail := 0
  let mut seed := 12345
  for seg in edge do
    for (mode, n) in [(0, 1), (1, 19), (2, 512)] do
      let (cxs, s) := genCxs mode n seed 300
      seed := s
      unless lockstep (bytesOf seg) 0 seg n cxs do edgeFail := edgeFail + 1
  f := f + (← expect s!"edge segments lockstep ({edgeFail} mismatches)" (edgeFail == 0))
  -- random segments: (context count, cases)
  let plan : List (Nat × Nat) := [(1, 400), (2, 300), (19, 600), (512, 400), (8192, 60), (65536, 24)]
  let mut cases := 0
  let mut fails := 0
  for (n, k) in plan do
    for i in [0:k] do
      let mode := i % 4
      let len := if i % 50 = 0 then 0 else if i % 50 = 1 then 1 else lcg (i + n) / 65536 % 80
      let (seg, s) := genBytes mode seed len
      let (cxs, s) := genCxs (i % 3) n s (50 + s / 65536 % 400)
      seed := s
      -- every 5th case: the segment sits inside a larger buffer
      let (buf, start) :=
        if i % 5 = 0 then
          let (pre, _) := genBytes 1 (s + 1) 7
          let (post, _) := genBytes 0 (s + 2) 5
          (bytesOf (pre ++ seg ++ post), pre.length)
        else (bytesOf seg, 0)
      cases := cases + 1
      unless lockstep buf start seg n cxs do
        fails := fails + 1
        if fails ≤ 5 then IO.eprintln s!"  lockstep mismatch: n {n} case {i} mode {mode} len {len}"
  f := f + (← expect s!"lockstep vs Spec.MQ ({fails}/{cases} mismatches)" (fails == 0))
  return f

/-- Runs the suite; returns the number of failures. -/
def run : IO Nat := do
  let a ← runKnown
  let b ← runLockstep
  let c ← runRoundTrips
  return a + b + c

end JBIG2.Tests.MQ
