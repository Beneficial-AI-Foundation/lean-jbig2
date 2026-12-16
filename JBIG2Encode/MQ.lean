import JBIG2Spec.MQ

/-!
# Reference MQ arithmetic encoder (T.88 Annex E, encoder side)

Plan.md §4 (C1), §5.2 "Arithmetic coder and integers", §5.3 (reference encoder: tests and
proofs only), §10 "The MQ coder is ported, not depended on".

A port of jpeg2000-lean@e8114f5 `Encode/MQ.lean` (a near-literal transcription of the ITU-T
T.800 Annex C encoder flowcharts) into the namespace `JBIG2.Encode.MQ`. Every definition keeps
its name and shape, so that the round-trip theorem C1 of task 2.4 (a port of `Spec/MQRoundTrip.lean`:
`decodeAll (encodeAll inits pairs) inits (pairs.map (·.1)) = pairs.map (·.2)`) stays a
renaming. It reuses the decoder specification `JBIG2Spec.MQ` (`qeTable`/`qeAt`, `CxState`,
`Contexts` of any length, `initContexts`, `freshContexts`, `bit15`, `renormFuel`). The T.88
clauses (numbering per the secondary sources below; T.88 Annex E mirrors T.800 Annex C with
`E` for `C`):

* E.2.1 — the encoder registers: `C` (32-bit register of which 28 bits are used:
  `0000cbbb bbbbbsss xxxxxxxx xxxxxxxx`, carry bit `c` = bit 27), `A` (16 bits), the counter
  `CT`, the byte buffer `B` and the byte pointer `BP` (`EncState`);
* E.2.2 — `ENCODE` (Figure E.3) dispatching to `CODE1` / `CODE0` (Figures E.4, E.5)
  (`encode`);
* E.2.3, E.2.4 — `CODELPS` (Figure E.6) and `CODEMPS` (Figure E.7), each with its
  conditional exchange (`codeLps`, `codeMps`);
* E.2.6 — `RENORME` (Figure E.8) (`renorme`);
* E.2.7 — `BYTEOUT` (Figure E.9), with bit stuffing after `0xFF` and carry propagation into
  `B` (`byteout`);
* E.2.8 — `INITENC` (Figure E.10) (`initenc`);
* E.2.9 — `FLUSH` (Figure E.11) with `SETBITS` (Figure E.12): the T.800 part (`setbits`,
  `flush`) and the T.88 end marker `0xFF 0xAC` (`flushT88`).

## Sources: secondary only

**The text of T.88 was not available** (itu.int is blocked from the sandbox; see
`docs/standard.md` §1.1). The T.88 figure numbers and the T.88-specific parts come from
SerenityOS `LibGfx/ImageFormats/MQArithmeticCoder.cpp` @5ed64982 (an encoder written against
T.88 08/2018 that quotes its flowcharts), and the H.2 test data. Two errors that SerenityOS
reports in T.88's encoder figures are **not** followed; T.800 Annex C (and jpeg2000-lean) is
followed instead:

* Figure E.8 (`RENORME`) draws the shifts `A <<= 1`, `C <<= 1`, `CT −= 1` outside the loop;
  they belong in the loop body (T.800 Figure C.8; `renormeStep`).
* Figure E.9 (`BYTEOUT`), bit-stuffing branch, masks with `C AND 0x7FFFFF`; T.800 Figure C.9
  has `0xFFFFF` (`byteout7`). With `0x7FFFFF` the H.2 output's 23rd byte would be `0x38`
  instead of `0x37`; the `#guard` below reproduces the H.2 bytes exactly.

## FLUSH: the T.800 part and the T.88 end marker

T.88 Figure E.11 (as transcribed by SerenityOS): `SETBITS`; `C <<= CT`; `BYTEOUT`;
`C <<= CT`; `BYTEOUT`; if `B ≠ 0xFF` then write `B` and set `B = 0xFF`; write `B` (= `0xFF`);
"optionally remove trailing `0x7FFF` pairs following the leading `0xFF`"; write `0xAC`.
Without the optional removal this is exactly the T.800 `FLUSH` output (which drops a final
`B = 0xFF`, T.800 C.2.9) followed by `0xFF 0xAC`:

* `flush` — the T.800 termination, kept bare because the C1 proof (task 2.4) relies on its
  output having no trailing `0xFF` and no marker inside the data;
* `flushT88` = `flush s ++ [0xFF, 0xAC]` — what a JBIG2 stream carries (the H.2 data ends in
  `0xFF 0xAC`). The decoder reads past-end bytes as `0xFF` (a marker) and stops at a marker,
  so both forms decode to the same decisions; C1 for `flushT88` follows from C1 for `flush`
  once 2.4 shows that appending a marker after `Syntax`-respecting data changes nothing.
  The optional `0x7FFF` removal is not done.

## Representation choices (kept from jpeg2000-lean)

* Registers are `Nat`; every write to `C` is masked to 32 bits (`% 2^32`), every write to
  `A` to 16 bits (`% 2^16`) and every load of `B` to 8 bits (`% 2^8`), as a fixed-width
  register would be. The `B` mask matters: after a carry into `B`, the 8-bit path loads
  `C >> 19`, which still holds the carry bit 27. `C OR 0xFFFF` is written arithmetically
  (`C / 2^16 * 2^16 + 0xFFFF`) so that proofs stay in `omega`.
* The output is accumulated in reverse (`outRev`): `BP = BP + 1` followed by a store into
  `B` is modelled as "push the finished byte `B` onto `outRev`, then load the new `B`".
* `INITENC` sets `BP = BPST − 1` and treats the byte "before the start" as `B = 0` (not
  `0xFF`, which would wrongly trigger bit stuffing; SerenityOS's `INITENC` takes that byte as
  a parameter and sets `CT = 13` when it is `0xFF`, which JBIG2 never needs since each
  arithmetic-coded segment starts its own code-word). That byte is pushed as the first element
  of `outRev` by the first `BYTEOUT` and dropped by `flush`. No carry can reach it: the first
  `BYTEOUT` happens after 12 shifts of an interval contained in `[0, 0x8000)`, so
  `C < 0x8000000` there.
* `RENORME` is a do-while loop written with a fuel of 16 (`JBIG2.Spec.MQ.renormFuel`);
  `renorme_fuel_suffices` proves that 16 iterations always reach `A ≥ 0x8000` when the loop
  is entered with `0 < A < 0x8000` (which `CODEMPS`/`CODELPS` guarantee).
* Contexts: any count, exactly as in the decoder spec (`Contexts` = `List CxState`;
  out-of-range reads see `CxState.init`, writes are dropped). `encodeFresh n` starts from
  `freshContexts n` (T.88 E.3.7) and mirrors `JBIG2.Spec.MQ.decodeFresh`.
-/

namespace JBIG2.Encode.MQ

open JBIG2.Spec.MQ

/-! ## Encoder registers (E.2.1) -/

/-- The MQ encoder state: registers `C`, `A`, `CT`, the byte buffer `B` and the bytes
already written (most recent first; the first element pushed is the dummy byte at
`BPST − 1`). -/
structure EncState where
  /-- Code register `C` (28 bits used; carry at bit 27). -/
  C : Nat
  /-- Interval register `A` (16 bits). -/
  A : Nat
  /-- Bit counter `CT`: shifts left before the next `BYTEOUT`. -/
  CT : Nat
  /-- Byte buffer `B` (the byte at `BP`, still subject to a carry). -/
  B : Nat
  /-- The finished bytes before `BP`, most recent first (includes the dummy byte at
  `BPST − 1` once the first `BYTEOUT` has run). -/
  outRev : List Nat
  deriving Repr, BEq, DecidableEq, Inhabited

/-! ## INITENC (E.2.8, Figure E.10) -/

/-- `INITENC` (Figure E.10): `A = 0x8000`, `C = 0`, `BP = BPST − 1`, `CT = 12`; the byte
before the start is taken as `B = 0`. -/
def initenc : EncState := { C := 0, A := 0x8000, CT := 12, B := 0, outRev := [] }

/-! ## BYTEOUT (E.2.7, Figure E.9) -/

/-- The 7-bit output case of `BYTEOUT` (after a `0xFF`): `BP = BP + 1`, `B = C >> 20`,
`C = C AND 0xFFFFF` (T.800 Figure C.9; T.88 Figure E.9 misprints `0x7FFFFF`), `CT = 7`
(`B` is an 8-bit register: the write is masked). -/
def byteout7 (s : EncState) : EncState :=
  { s with outRev := s.B :: s.outRev, B := s.C / 0x100000 % 0x100, C := s.C % 0x100000, CT := 7 }

/-- The 8-bit output case of `BYTEOUT`: `BP = BP + 1`, `B = C >> 19`, `C = C AND 0x7FFFF`,
`CT = 8` (`B` is an 8-bit register: the write is masked, which drops the carry bit 27 of
`C` after it has been propagated into the previous `B`). -/
def byteout8 (s : EncState) : EncState :=
  { s with outRev := s.B :: s.outRev, B := s.C / 0x80000 % 0x100, C := s.C % 0x80000, CT := 8 }

/-- `BYTEOUT` (Figure E.9).

* `B = 0xFF`: bit stuffing, the 7-bit case;
* else `C < 0x8000000` (no carry): the 8-bit case;
* else carry: `B = B + 1`; if now `B = 0xFF` then `C = C AND 0x7FFFFFF` and the 7-bit case,
  else the 8-bit case. -/
def byteout (s : EncState) : EncState :=
  if s.B = 0xFF then
    byteout7 s
  else if s.C < 0x8000000 then
    byteout8 s
  else
    let s := { s with B := s.B + 1 }
    if s.B = 0xFF then
      byteout7 { s with C := s.C % 0x8000000 }
    else
      byteout8 s

/-! ## RENORME (E.2.6, Figure E.8) -/

/-- One pass of the `RENORME` loop body: `A = A << 1`; `C = C << 1`; `CT = CT − 1`;
`if CT = 0 then BYTEOUT` (inside the loop, as in T.800 Figure C.8; T.88 Figure E.8 misdraws
the shifts outside it). -/
def renormeStep (s : EncState) : EncState :=
  let s := { s with A := s.A * 2 % 0x10000, C := s.C * 2 % 0x100000000, CT := s.CT - 1 }
  if s.CT = 0 then byteout s else s

/-- The `RENORME` do-while loop with explicit fuel: run the body, stop once
`A AND 0x8000 ≠ 0` (or the fuel is spent). -/
def renormeLoop : Nat → EncState → EncState
  | 0, s => s
  | fuel + 1, s =>
    let s := renormeStep s
    if bit15 s.A then s else renormeLoop fuel s

/-- `RENORME` (Figure E.8), with the fuel `JBIG2.Spec.MQ.renormFuel = 16`
(`renorme_fuel_suffices`). -/
def renorme (s : EncState) : EncState := renormeLoop renormFuel s

/-! ## CODEMPS / CODELPS (E.2.3, E.2.4, Figures E.6, E.7) -/

/-- `CODELPS` (Figure E.6): `A = A − Qe`; if `A < Qe` then `C = C + Qe` else `A = Qe`
(conditional exchange); `MPS(CX)` is inverted when `SWITCH`; `I(CX) = NLPS`; `RENORME`.
Returns the new encoder state and the new context state. -/
def codeLps (s : EncState) (st : CxState) : EncState × CxState :=
  let e := qeAt st.index
  let A := (s.A - e.qe) % 0x10000
  let s :=
    if A < e.qe then { s with A, C := (s.C + e.qe) % 0x100000000 }
    else { s with A := e.qe }
  let st : CxState := { index := e.nlps, mps := if e.switch then !st.mps else st.mps }
  (renorme s, st)

/-- `CODEMPS` (Figure E.7): `A = A − Qe`; if `A AND 0x8000 = 0` then (if `A < Qe` then
`A = Qe` else `C = C + Qe`; `I(CX) = NMPS`; `RENORME`) else `C = C + Qe`.
Returns the new encoder state and the new context state. -/
def codeMps (s : EncState) (st : CxState) : EncState × CxState :=
  let e := qeAt st.index
  let A := (s.A - e.qe) % 0x10000
  if bit15 A then
    ({ s with A, C := (s.C + e.qe) % 0x100000000 }, st)
  else
    let s :=
      if A < e.qe then { s with A := e.qe }
      else { s with A, C := (s.C + e.qe) % 0x100000000 }
    (renorme s, { st with index := e.nmps })

/-! ## ENCODE (E.2.2, Figures E.3–E.5) -/

/-- `ENCODE` (Figure E.3) with `CODE1` / `CODE0` (Figures E.4, E.5): code the decision `d`
in context `cx` — `CODEMPS` when `d = MPS(CX)`, `CODELPS` otherwise. -/
def encode (s : EncState) (cxs : Contexts) (cx : Nat) (d : Bool) : EncState × Contexts :=
  let st := cxs.get cx
  let (s, st) := if d == st.mps then codeMps s st else codeLps s st
  (s, cxs.put cx st)

/-- Encode the `(context, decision)` pairs in order. -/
def encodeMany (s : EncState) (cxs : Contexts) : List (Nat × Bool) → EncState × Contexts
  | [] => (s, cxs)
  | (cx, d) :: rest =>
    let (s, cxs) := encode s cxs cx d
    encodeMany s cxs rest

/-! ## FLUSH (E.2.9, Figures E.11, E.12) -/

/-- `SETBITS` (Figure E.12): `TEMPC = C + A`; `C = C OR 0xFFFF`; if `C ≥ TEMPC` then
`C = C − 0x8000`. -/
def setbits (s : EncState) : EncState :=
  let tempc := s.C + s.A
  let c := s.C / 0x10000 * 0x10000 + 0xFFFF
  { s with C := (if c ≥ tempc then c - 0x8000 else c) % 0x100000000 }

/-- The T.800 part of `FLUSH` (T.800 Figure C.11 = the first half of T.88 Figure E.11):
`SETBITS`; `C = C << CT`; `BYTEOUT`; `C = C << CT`; `BYTEOUT`; the final `B` is written unless
it is `0xFF`. Returns the code-word, without the dummy byte at `BPST − 1` and without the
T.88 end marker (see `flushT88`). -/
def flush (s : EncState) : List UInt8 :=
  let s := setbits s
  let s := byteout { s with C := s.C * 2 ^ s.CT % 0x100000000 }
  let s := byteout { s with C := s.C * 2 ^ s.CT % 0x100000000 }
  let out := if s.B = 0xFF then s.outRev else s.B :: s.outRev
  (out.reverse.drop 1).map UInt8.ofNat

/-- The T.88 `FLUSH` (Figure E.11): the T.800 termination `flush` followed by the end marker
`0xFF 0xAC` (without the optional removal of trailing `0x7FFF` pairs). -/
def flushT88 (s : EncState) : List UInt8 := flush s ++ [0xFF, 0xAC]

/-- Encode the `(context, decision)` pairs with the contexts initialised from `inits`
(context `k` in state `inits[k]`, `MPS = 0`) and terminate with the bare `flush` (the form
the round trip C1 is stated for). -/
def encodeAll (inits : List Nat) (pairs : List (Nat × Bool)) : List UInt8 :=
  flush (encodeMany initenc (initContexts inits) pairs).1

/-- `encodeAll` terminated with the T.88 `FLUSH` (`flushT88`): the bytes a JBIG2 stream carries. -/
def encodeAllT88 (inits : List Nat) (pairs : List (Nat × Bool)) : List UInt8 :=
  flushT88 (encodeMany initenc (initContexts inits) pairs).1

/-- The JBIG2 entry point, mirror of `JBIG2.Spec.MQ.decodeFresh`: `n` contexts reset to
`I = 0`, `MPS = 0` (E.3.7), the pairs encoded and terminated with the T.88 `FLUSH`. -/
def encodeFresh (n : Nat) (pairs : List (Nat × Bool)) : List UInt8 :=
  flushT88 (encodeMany initenc (freshContexts n) pairs).1

/-- `flushT88` is the bare `flush` followed by `0xFF 0xAC`. -/
theorem flushT88_eq (s : EncState) : flushT88 s = flush s ++ [0xFF, 0xAC] := rfl

/-- `encodeAllT88` is `encodeAll` followed by `0xFF 0xAC`. -/
theorem encodeAllT88_eq (inits : List Nat) (pairs : List (Nat × Bool)) :
    encodeAllT88 inits pairs = encodeAll inits pairs ++ [0xFF, 0xAC] := rfl

/-- `encodeFresh n` is `encodeAllT88` with `n` contexts starting at row 0. -/
theorem encodeFresh_eq_encodeAllT88 (n : Nat) (pairs : List (Nat × Bool)) :
    encodeFresh n pairs = encodeAllT88 (List.replicate n 0) pairs := by
  simp only [encodeFresh, encodeAllT88, freshContexts_eq_initContexts]

/-! ## Termination of RENORME -/

/-- The `A` register after one `RENORME` body. -/
theorem renormeStep_A (s : EncState) : (renormeStep s).A = s.A * 2 % 0x10000 := by
  simp only [renormeStep]
  split
  · simp only [byteout, byteout7, byteout8]
    split
    · rfl
    · split
      · rfl
      · split <;> rfl
  · rfl

/-- Generalised fuel lemma for `renormeLoop`. -/
theorem renormeLoop_bit15 (n : Nat) (s : EncState) (h0 : 0 < s.A) (h1 : s.A < 0x8000)
    (hn : 0x8000 ≤ s.A * 2 ^ n) :
    0x8000 ≤ (renormeLoop n s).A ∧ (renormeLoop n s).A < 0x10000 := by
  induction n generalizing s with
  | zero => simp at hn; omega
  | succ n ih =>
    have hA : (renormeStep s).A = s.A * 2 := by rw [renormeStep_A]; omega
    simp only [renormeLoop]
    split
    · rename_i hb
      rw [bit15_iff _ (by omega)] at hb
      omega
    · rename_i hb
      rw [bit15_iff _ (by omega)] at hb
      apply ih _ (by omega) (by omega)
      rw [hA, Nat.mul_assoc, ← Nat.pow_succ']
      exact hn

/-- `renorme_fuel_suffices`: entered with `0 < A < 0x8000`, the 16-iteration `RENORME`
exits through its loop test (`A AND 0x8000 ≠ 0`) and leaves a 16-bit `A ≥ 0x8000`. -/
theorem renorme_fuel_suffices (s : EncState) (h0 : 0 < s.A) (h1 : s.A < 0x8000) :
    0x8000 ≤ (renorme s).A ∧ (renorme s).A < 0x10000 := by
  apply renormeLoop_bit15 _ _ h0 h1
  show 0x8000 ≤ s.A * 2 ^ 16
  omega

/-- `ENCODE` keeps `A` in `[0x8000, 0x10000)`; in particular every `RENORME` it runs is
entered with `0 < A < 0x8000` and so terminates through its loop test. -/
theorem encode_A_range (s : EncState) (cxs : Contexts) (cx : Nat) (d : Bool)
    (h0 : 0x8000 ≤ s.A) (h1 : s.A < 0x10000) :
    0x8000 ≤ (encode s cxs cx d).1.A ∧ (encode s cxs cx d).1.A < 0x10000 := by
  have hq := qeAt_qe_bounds (cxs.get cx).index
  simp only [encode]
  split
  · simp only [codeMps]
    split
    · rename_i hb
      simp only
      rw [bit15_iff _ (by omega)] at hb
      omega
    · rename_i hb
      rw [bit15_iff _ (by omega)] at hb
      apply renorme_fuel_suffices <;> split <;> simp <;> omega
  · simp only [codeLps]
    apply renorme_fuel_suffices <;> split <;> simp <;> omega

/-! ## Tests (T.88 Annex H.2 and pseudo-random round trips) -/

/-- The H.2 test sequence as `(context, decision)` pairs: one context (`CX = 0`), the 256
bits of `t88Data`, MSB first. -/
def t88Pairs : List (Nat × Bool) := (bitsOf t88Data).map fun d => (0, d)

/- H.2: the T.88 `FLUSH` output is exactly `t88Encoded`; the bare T.800 output is it
without the final `0xFF 0xAC`. -/
#guard encodeFresh 1 t88Pairs = t88Encoded
#guard encodeAllT88 [0] t88Pairs = t88Encoded
#guard encodeAll [0] t88Pairs ++ [0xFF, 0xAC] = t88Encoded
#guard encodeFresh 65536 ((bitsOf t88Data).map fun d => (65535, d)) = t88Encoded

/-- Run `encodeMany` and check after every decision that `B` is an 8-bit value and `A` is in
`[0x8000, 0x10000)` (test only: a missing `B` mask is hidden by `UInt8.ofNat` truncation). -/
private def registersOk (s : EncState) (cxs : Contexts) : List (Nat × Bool) → Bool
  | [] => true
  | (cx, d) :: rest =>
    let (s, cxs) := encode s cxs cx d
    s.B < 0x100 && 0x8000 ≤ s.A && s.A < 0x10000 && s.C < 0x100000000 &&
      registersOk s cxs rest

/-- A linear congruential generator of `(context, decision)` pairs over `n` contexts (test
only): a decision is `1` with probability about `p/256`, so contexts adapt and long runs and
carries occur. -/
private def lcgPairs : Nat → Nat → Nat → Nat → List (Nat × Bool)
  | 0, _, _, _ => []
  | k + 1, n, p, x =>
    let x := (x * 1103515245 + 12345) % 0x80000000
    (x / 0x10000 % (max n 1), x / 0x100 % 0x100 < p) :: lcgPairs k n p x

/-- Round trip of `pairs` over `n` fresh contexts through the spec decoder, for both
terminations, plus the register checks. -/
private def roundTripOk (n : Nat) (pairs : List (Nat × Bool)) : Bool :=
  let cxList := pairs.map (·.1)
  let ds := pairs.map (·.2)
  decodeFresh (encodeFresh n pairs) n cxList == ds &&
    decodeAll (encodeAll (List.replicate n 0) pairs) (List.replicate n 0) cxList == ds &&
    registersOk initenc (freshContexts n) pairs

#guard registersOk initenc (freshContexts 1) t88Pairs
#guard roundTripOk 1 t88Pairs
/- Pseudo-random sequences: various context counts and skews (small sizes: `byteAt` is
linear). -/
#guard (List.range 6).all fun seed => roundTripOk 1 (lcgPairs 400 1 128 seed)
/- Uniform bits, about 300 output bytes each: several stuffed `0xFF` bytes and about ten
carries per sequence. -/
#guard (List.range 8).all fun seed => roundTripOk 1 (lcgPairs 2400 1 128 seed)
#guard (List.range 6).all fun seed => roundTripOk 5 (lcgPairs 400 5 20 seed)
#guard (List.range 6).all fun seed => roundTripOk 19 (lcgPairs 400 19 240 seed)
#guard (List.range 4).all fun seed => roundTripOk 512 (lcgPairs 300 512 60 seed)
/- Highly skewed data: long MPS runs, many `0xFF` output bytes and carries. -/
#guard (List.range 6).all fun seed => roundTripOk 2 (lcgPairs 2000 2 1 seed)
#guard (List.range 6).all fun seed => roundTripOk 3 (lcgPairs 600 3 255 seed)
/- Empty input: the encoder still terminates. -/
#guard roundTripOk 1 []
#guard encodeFresh 0 [] = encodeAll [] [] ++ [0xFF, 0xAC]

end JBIG2.Encode.MQ
