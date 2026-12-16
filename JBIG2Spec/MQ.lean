/-!
# Spec: the MQ arithmetic decoder (T.88 Annex E)

Plan.md §4 (C1, C2), §5.1 (spec/implementation pattern), §5.2 "Arithmetic coder and
integers", §10 "The MQ coder is ported, not depended on".

A port of jpeg2000-lean@e8114f5 `Spec/MQ.lean` (a near-literal transcription of ITU-T T.800
Annex C, decoder side) into the namespace `JBIG2.Spec.MQ`, re-read against ITU-T T.88
(08/2018) Annex E "Arithmetic coding" and Annex G "Arithmetic decoding procedure (software
conventions)". Names, the `State` record and the shape of every definition are kept from
jpeg2000-lean so that the later ports (reference encoder, fast decoder, C1, C2) stay
mechanical. The T.88 clauses that each definition implements:

* Table E.1 — the 47-state probability estimation table (`qeTable`);
* E.3.1 — decoder registers: `C` (32 bits, `Chigh` = bits 31..16, `Clow` = bits 15..0), `A`
  (16 bits), the counter `CT` and the byte pointer `BP` (`State`);
* E.3.2 — `DECODE` (Figure E.15) with `MPS_EXCHANGE` (Figure E.16) and `LPS_EXCHANGE`
  (Figure E.17) (`decode`, `mpsExchange`, `lpsExchange`);
* E.3.3 — `RENORMD` (Figure E.18) (`renormd`);
* E.3.4 — `BYTEIN` (Figure E.19) (`bytein`);
* E.3.5 — `INITDEC` (Figure E.20) (`initdec`);
* E.3.7 — resetting the statistics: every context starts at `I = 0`, `MPS = 0`
  (`freshContexts`);
* H.2 — the arithmetic coding test sequence (`t88Encoded`, `t88Data`, the `#guard` at the end).

## Sources of the re-reading: secondary only

**The text of T.88 was not available** (itu.int is blocked from the sandbox; see
`docs/standard.md` §1.1). The re-reading was done against three independent decoders that
quote T.88's figure numbers, at the commits pinned in `docs/standard.md` §1.2:

* [S] SerenityOS `LibGfx/ImageFormats/MQArithmeticCoder.{h,cpp}` @5ed64982 — written against
  T.88 08/2018, names follow the flowcharts; decoder = Annex E with the Annex G replacements
  (Figures G.1–G.3 for E.20, E.15, E.19);
* [J] jbig2dec `jbig2_arith.c` @27817ffb — cites the 2000 edition (software conventions there
  are Figures F.1–F.3); read only, nothing copied (AGPL);
* [H] hayro-jbig2 `src/arithmetic_decoder.rs` @82b252bc — same software conventions.

| Item | jpeg2000-lean (T.800 Annex C) | [S] / [J] / [H] (T.88 Annex E, G) | Verdict |
|---|---|---|---|
| Qe table: 47 rows of `Qe`, `NMPS`, `NLPS`, `SWITCH` | Table C.2 | Table E.1 in [S]; tables of [J], [H] | identical: all four tables extracted by script and compared row by row |
| Row 46 (non-adaptive) | `0x5601, 46, 46, 0` | same in all three | identical; unused by JBIG2 contexts (they start at row 0) |
| `C` register layout | 32 bits, `Chigh` = bits 31..16 | E.3.1 in [S]: `u32 C` = `C_high`, `C_low`; [J], [H] the same | identical |
| `BYTEIN` | `0xFF` then `B1 > 0x8F`: marker, `C += 0xFF00`, `CT = 8`, `BP` kept; `0xFF` else: `C += B << 9`, `CT = 7`; else `C += B << 8`, `CT = 8` | same three branches and the same `0x8F` threshold in all three, complemented (Annex G: `C += 0xFF00 − (B << 8)`, `0xFE00 − (B << 9)`, marker adds `0`) | same branch structure; complement convention, see `DECODE` row |
| Past the end of the data | `byteAt` = `0xFF`: a marker, `1` bits forever | [S], [H]: past-end bytes read as `0xFF` (identical); [J]: one `0x00` byte, then a synthetic `0xFF 0x90` marker | identical to [S], [H]; [J] differs only on data that ends without a marker |
| `INITDEC` | `C = B << 16`, `BYTEIN`, `C <<= 7`, `CT −= 7`, `A = 0x8000` | Figure E.20 per [S]; Annex G (G.1): `C = (B XOR 0xFF) << 16`, rest identical | identical up to the complement |
| `DECODE` | `A −= Qe`; `Chigh < Qe` → `LPS_EXCHANGE`; else `Chigh −= Qe`, then `MPS_EXCHANGE` if `A < 0x8000` | Annex G (G.2), used by all three: `A −= Qe`; `Chigh < A` → MPS path (`MPS_EXCHANGE` if `A < 0x8000`); else `Chigh −= A`, `LPS_EXCHANGE` | same decisions: the Annex G decoder holds the complement of `C` (`decodeG`, checked below to agree with `decode` on H.2 and on pseudo-random data) |
| `MPS_EXCHANGE`, `LPS_EXCHANGE` | Figures C.17, C.16 | Figures E.16, E.17 in [S]; [J], [H] the same | identical (the T.800 and T.88 figure numbers for the two exchanges are swapped) |
| `RENORMD` | do-while: `CT = 0` → `BYTEIN`; `A <<= 1`; `C <<= 1`; `CT −= 1`; until `A ≥ 0x8000` | Figure E.18 in [S], [J]; [H] shifts in batches with the same result | identical |
| Contexts | `List CxState`, 19 in Tier-1 | `GB` 2^10..2^16, `GR` 2^13, 512 per `IAx`, `2^SBSYMCODELEN` for `IAID`; E.3.7 resets to `I = 0`, `MPS = 0` | generalised: any count (`freshContexts n`) |
| H.2 test sequence | `t88Encoded`, `t88Data` | [J]'s `TEST` stream: the same 30 bytes | `#guard` below passes |

**What differs from T.800 Annex C.** In the decoder, nothing: the Qe table, the register
layout, `BYTEIN` (including the `0xFF` / `> 0x8F` marker rule), `INITDEC`, `DECODE`, both
exchanges and `RENORMD` are the same procedures. T.88 additionally gives the Annex G
"software conventions" decoder, an equivalent variant with `C` complemented; the three
decoders read implement that variant, this spec keeps the Annex E form (shared with T.800
and jpeg2000-lean's proofs). The context count is the only change from jpeg2000-lean.
Encoder side (for task 2.2): [S] reports two errors in T.88's encoder figures: Figure E.8
(`RENORME`) draws the shifts outside the loop, and Figure E.9 (`BYTEOUT`) masks with
`0x7FFFFF` where T.800 Figure C.9 has `0xFFFFF`. T.800 is correct in both places. The T.88
`FLUSH` appends `0xFF 0xAC` after the T.800 output.

## Representation choices (this is a spec: readability and proofs, not speed)

* Registers are `Nat`; every write is masked explicitly (`% 2^32` for `C`, `% 2^16` for `A`).
* The compressed data is a `List UInt8` and `B` is `byteAt data BP` (`List.getD`: linear, so
  compare spec and fast decoders only on small inputs). Reading past the end yields `0xFF`,
  hence a marker, so `BYTEIN` feeds `1` bits forever without advancing. The decoder is total
  on every byte string.
* `RENORMD` runs on a fuel of 16 (`renormFuel`); `renormd_fuel_suffices` proves the fuel
  is enough whenever the loop starts with `0 < A < 0x8000`, which `DECODE` guarantees
  (`decode_A_range`).
* Contexts are `Nat` indices into a `List CxState` of any length `n` (`Contexts`). A
  JBIG2 coding procedure starts from `freshContexts n`. Reads at an index `≥ n` return the
  default `{ index := 0, mps := false }` (`Contexts.get_of_length_le`), and writes there
  change nothing (`Contexts.put_of_length_le`). So decoding is defined for every context
  index. The decoding procedures of later tasks only use indices below `n`.
* The decision `D` is a `Bool` (`true` = 1); `MPS(CX)` is a `Bool` too.
-/

namespace JBIG2.Spec.MQ

/-! ## Table E.1 -/

/-- One row of T.88 Table E.1 (= T.800 Table C.2): the LPS probability estimate `Qe` and the
next-state indices after an MPS (`NMPS`) or LPS (`NLPS`) renormalisation; `switch` says whether
the sense of the MPS is inverted after an LPS. -/
structure QeEntry where
  /-- `Qe_Value` (hexadecimal column of Table E.1). -/
  qe : Nat
  /-- `NMPS`: next index after an MPS. -/
  nmps : Nat
  /-- `NLPS`: next index after an LPS. -/
  nlps : Nat
  /-- `SWITCH`: exchange the MPS sense on an LPS. -/
  switch : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

/-- T.88 Table E.1 "Qe values and probability estimation", rows `Index = 0 … 46`, as
`⟨Qe_Value, NMPS, NLPS, SWITCH⟩`. -/
def qeTable : List QeEntry :=
  [ ⟨0x5601,  1,  1, true ⟩,   -- 0
    ⟨0x3401,  2,  6, false⟩,   -- 1
    ⟨0x1801,  3,  9, false⟩,   -- 2
    ⟨0x0AC1,  4, 12, false⟩,   -- 3
    ⟨0x0521,  5, 29, false⟩,   -- 4
    ⟨0x0221, 38, 33, false⟩,   -- 5
    ⟨0x5601,  7,  6, true ⟩,   -- 6
    ⟨0x5401,  8, 14, false⟩,   -- 7
    ⟨0x4801,  9, 14, false⟩,   -- 8
    ⟨0x3801, 10, 14, false⟩,   -- 9
    ⟨0x3001, 11, 17, false⟩,   -- 10
    ⟨0x2401, 12, 18, false⟩,   -- 11
    ⟨0x1C01, 13, 20, false⟩,   -- 12
    ⟨0x1601, 29, 21, false⟩,   -- 13
    ⟨0x5601, 15, 14, true ⟩,   -- 14
    ⟨0x5401, 16, 14, false⟩,   -- 15
    ⟨0x5101, 17, 15, false⟩,   -- 16
    ⟨0x4801, 18, 16, false⟩,   -- 17
    ⟨0x3801, 19, 17, false⟩,   -- 18
    ⟨0x3401, 20, 18, false⟩,   -- 19
    ⟨0x3001, 21, 19, false⟩,   -- 20
    ⟨0x2801, 22, 19, false⟩,   -- 21
    ⟨0x2401, 23, 20, false⟩,   -- 22
    ⟨0x2201, 24, 21, false⟩,   -- 23
    ⟨0x1C01, 25, 22, false⟩,   -- 24
    ⟨0x1801, 26, 23, false⟩,   -- 25
    ⟨0x1601, 27, 24, false⟩,   -- 26
    ⟨0x1401, 28, 25, false⟩,   -- 27
    ⟨0x1201, 29, 26, false⟩,   -- 28
    ⟨0x1101, 30, 27, false⟩,   -- 29
    ⟨0x0AC1, 31, 28, false⟩,   -- 30
    ⟨0x09C1, 32, 29, false⟩,   -- 31
    ⟨0x08A1, 33, 30, false⟩,   -- 32
    ⟨0x0521, 34, 31, false⟩,   -- 33
    ⟨0x0441, 35, 32, false⟩,   -- 34
    ⟨0x02A1, 36, 33, false⟩,   -- 35
    ⟨0x0221, 37, 34, false⟩,   -- 36
    ⟨0x0141, 38, 35, false⟩,   -- 37
    ⟨0x0111, 39, 36, false⟩,   -- 38
    ⟨0x0085, 40, 37, false⟩,   -- 39
    ⟨0x0049, 41, 38, false⟩,   -- 40
    ⟨0x0025, 42, 39, false⟩,   -- 41
    ⟨0x0015, 43, 40, false⟩,   -- 42
    ⟨0x0009, 44, 41, false⟩,   -- 43
    ⟨0x0005, 45, 42, false⟩,   -- 44
    ⟨0x0001, 45, 43, false⟩,   -- 45
    ⟨0x5601, 46, 46, false⟩ ]  -- 46 (non-adaptive state; no JBIG2 context starts here)

/-- Number of probability states (rows of Table E.1). -/
def numStates : Nat := 47

#guard qeTable.length = numStates
#guard qeTable.all fun e => e.nmps < numStates && e.nlps < numStates
#guard qeTable.all fun e => 0 < e.qe && e.qe ≤ 0x5601
#guard (qeTable.filter (·.switch)).length = 3

/-- Default row returned for an out-of-range index (never reached from a valid context);
row 0 of Table E.1. -/
def defaultEntry : QeEntry := ⟨0x5601, 1, 1, true⟩

/-- Row `i` of Table E.1 (total: `defaultEntry` past row 46). -/
def qeAt (i : Nat) : QeEntry := qeTable.getD i defaultEntry

#guard qeAt 0 = ⟨0x5601, 1, 1, true⟩
#guard qeAt 3 = ⟨0x0AC1, 4, 12, false⟩
#guard qeAt 5 = ⟨0x0221, 38, 33, false⟩
#guard qeAt 13 = ⟨0x1601, 29, 21, false⟩
#guard qeAt 16 = ⟨0x5101, 17, 15, false⟩
#guard qeAt 32 = ⟨0x08A1, 33, 30, false⟩
#guard qeAt 39 = ⟨0x0085, 40, 37, false⟩
#guard qeAt 45 = ⟨0x0001, 45, 43, false⟩
#guard qeAt 46 = ⟨0x5601, 46, 46, false⟩

/-! ## Contexts (E.2.4, E.3.7) -/

/-- The adaptive state of one context `CX`: the index `I(CX)` into Table E.1 (`< 47`) and
the sense `MPS(CX)` of the more probable symbol (`true` = 1). -/
structure CxState where
  /-- `I(CX)`: row of Table E.1. -/
  index : Nat
  /-- `MPS(CX)`. -/
  mps : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The table of context states, indexed by the context number `CX`; its length is the
context count of the coding procedure (any `Nat`). -/
abbrev Contexts := List CxState

/-- The state every context starts in, and the value read at an index past the end:
`I = 0`, `MPS = 0` (E.3.7). -/
def CxState.init : CxState := { index := 0, mps := false }

/-- Context table with context `k` starting in state `I = inits[k]`, `MPS = 0` (kept from
jpeg2000-lean, where Tier-1 starts some contexts in other states). -/
def initContexts (inits : List Nat) : Contexts :=
  inits.map fun i => { index := i, mps := false }

/-- `n` contexts, all reset to `I = 0`, `MPS = 0` (T.88 E.3.7, "reset all the arithmetic coding
statistics to zero"). JBIG2 uses `n = 2^16` for generic regions, `2^13` for refinement, 512 per
`IAx` procedure and `2^SBSYMCODELEN` for `IAID`. -/
def freshContexts (n : Nat) : Contexts := List.replicate n CxState.init

/-- State of context `cx` (total: `CxState.init` out of range). -/
def Contexts.get (cxs : Contexts) (cx : Nat) : CxState :=
  cxs.getD cx { index := 0, mps := false }

/-- Replace the state of context `cx` (a no-op out of range). -/
def Contexts.put (cxs : Contexts) (cx : Nat) (st : CxState) : Contexts :=
  cxs.set cx st

/-- `freshContexts n` is `initContexts` of `n` zeros. -/
theorem freshContexts_eq_initContexts (n : Nat) :
    freshContexts n = initContexts (List.replicate n 0) := by
  simp [freshContexts, initContexts, CxState.init, List.map_replicate]

/-- `freshContexts n` has exactly `n` contexts. -/
@[simp] theorem freshContexts_length (n : Nat) : (freshContexts n).length = n := by
  simp [freshContexts]

/-- Every context of `freshContexts n` (and every index past the end) reads `CxState.init`. -/
@[simp] theorem freshContexts_get (n cx : Nat) : (freshContexts n).get cx = CxState.init := by
  simp only [Contexts.get, freshContexts, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

/-- `put` keeps the number of contexts. -/
@[simp] theorem Contexts.put_length (cxs : Contexts) (cx : Nat) (st : CxState) :
    (cxs.put cx st).length = cxs.length := by
  simp [Contexts.put]

/-- A read at an index `≥` the context count returns `CxState.init`. -/
theorem Contexts.get_of_length_le (cxs : Contexts) (cx : Nat) (h : cxs.length ≤ cx) :
    cxs.get cx = CxState.init := by
  simp [Contexts.get, List.getD_eq_getElem?_getD, List.getElem?_eq_none h, CxState.init]

/-- A write at an index `≥` the context count changes nothing. -/
theorem Contexts.put_of_length_le (cxs : Contexts) (cx : Nat) (st : CxState)
    (h : cxs.length ≤ cx) : cxs.put cx st = cxs := by
  simp [Contexts.put, List.set_eq_of_length_le h]

/-- Reading back a context just written (index below the count). -/
@[simp] theorem Contexts.get_put_self (cxs : Contexts) (cx : Nat) (st : CxState)
    (h : cx < cxs.length) : (cxs.put cx st).get cx = st := by
  simp [Contexts.get, Contexts.put, List.getD_eq_getElem?_getD, h]

/-- Writing one context leaves every other context unchanged. -/
@[simp] theorem Contexts.get_put_ne (cxs : Contexts) (cx cx' : Nat) (st : CxState)
    (h : cx ≠ cx') : (cxs.put cx st).get cx' = cxs.get cx' := by
  simp [Contexts.get, Contexts.put, List.getD_eq_getElem?_getD, List.getElem?_set_ne h]

/-! ## Decoder registers (E.3.1) -/

/-- The MQ decoder state: registers `C` (32 bits), `A` (16 bits), `CT`, the byte pointer
`BP` and the compressed data it points into. -/
structure State where
  /-- Code register `C`; `Chigh = C / 2^16`, `Clow = C % 2^16`. -/
  C : Nat
  /-- Interval register `A`. -/
  A : Nat
  /-- Bit counter `CT`. -/
  CT : Nat
  /-- Byte pointer `BP` (index into `data`). -/
  pos : Nat
  /-- The compressed data of the segment. -/
  data : List UInt8
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Byte `i` of the data; `0xFF` past the end (reads as a marker, E.3.4). -/
def byteAt (data : List UInt8) (i : Nat) : Nat := (data.getD i 0xFF).toNat

/-- `Chigh`: the upper 16 bits of `C`. -/
def State.chigh (s : State) : Nat := s.C / 0x10000 % 0x10000

/-- `A AND 0x8000 ≠ 0`, i.e. bit 15 of `A` is set. -/
def bit15 (a : Nat) : Bool := a / 0x8000 % 2 == 1

/-! ## BYTEIN (E.3.4, Figure E.19) -/

/-- `BYTEIN` (Figure E.19). `B = byteAt data BP`, `B1 = byteAt data (BP + 1)`.

* `B = 0xFF` and `B1 > 0x8F` (a marker): `C = C + 0xFF00`, `CT = 8`, `BP` unchanged;
* `B = 0xFF` otherwise: `BP = BP + 1`, `C = C + (B << 9)`, `CT = 7` (bit stuffing);
* else: `BP = BP + 1`, `C = C + (B << 8)`, `CT = 8`. -/
def bytein (s : State) : State :=
  if byteAt s.data s.pos = 0xFF then
    if byteAt s.data (s.pos + 1) > 0x8F then
      { s with C := (s.C + 0xFF00) % 0x100000000, CT := 8 }
    else
      let bp := s.pos + 1
      { s with pos := bp, C := (s.C + byteAt s.data bp * 0x200) % 0x100000000, CT := 7 }
  else
    let bp := s.pos + 1
    { s with pos := bp, C := (s.C + byteAt s.data bp * 0x100) % 0x100000000, CT := 8 }

/-! ## INITDEC (E.3.5, Figure E.20) -/

/-- `INITDEC` (Figure E.20): `BP = BPST`, `C = B << 16`, `BYTEIN`, `C = C << 7`,
`CT = CT − 7`, `A = 0x8000`. -/
def initdec (data : List UInt8) : State :=
  let s : State := { C := byteAt data 0 * 0x10000, A := 0, CT := 0, pos := 0, data }
  let s := bytein s
  { s with C := s.C * 0x80 % 0x100000000, CT := s.CT - 7, A := 0x8000 }

/-! ## RENORMD (E.3.3, Figure E.18) -/

/-- One pass of the `RENORMD` loop body: `if CT = 0 then BYTEIN`; `A = A << 1`;
`C = C << 1`; `CT = CT − 1`. -/
def renormStep (s : State) : State :=
  let s := if s.CT = 0 then bytein s else s
  { s with A := s.A * 2 % 0x10000, C := s.C * 2 % 0x100000000, CT := s.CT - 1 }

/-- The `RENORMD` do-while loop with explicit fuel: run the body, stop once
`A AND 0x8000 ≠ 0` (or the fuel is spent). -/
def renormLoop : Nat → State → State
  | 0, s => s
  | fuel + 1, s =>
    let s := renormStep s
    if bit15 s.A then s else renormLoop fuel s

/-- Fuel for `RENORMD`: 16 iterations always suffice (`renormd_fuel_suffices`). -/
def renormFuel : Nat := 16

/-- `RENORMD` (Figure E.18). -/
def renormd (s : State) : State := renormLoop renormFuel s

/-! ## DECODE (E.3.2, Figures E.15–E.17) -/

/-- `LPS_EXCHANGE` (Figure E.17; T.800 Figure C.16), run with `A` already reduced by `Qe`.
Returns `D`, the new `A` and the new context state. -/
def lpsExchange (A : Nat) (st : CxState) : Bool × Nat × CxState :=
  let e := qeAt st.index
  if A < e.qe then
    (st.mps, e.qe, { st with index := e.nmps })
  else
    (!st.mps, e.qe,
      { index := e.nlps, mps := if e.switch then !st.mps else st.mps })

/-- `MPS_EXCHANGE` (Figure E.16; T.800 Figure C.17), run with `A` already reduced by `Qe`.
Returns `D` and the new context state (`A` is unchanged). -/
def mpsExchange (A : Nat) (st : CxState) : Bool × CxState :=
  let e := qeAt st.index
  if A < e.qe then
    (!st.mps, { index := e.nlps, mps := if e.switch then !st.mps else st.mps })
  else
    (st.mps, { st with index := e.nmps })

/-- `DECODE` (Figure E.15): decode one decision `D` in context `cx`.

`A = A − Qe(I(CX))`; if `Chigh < Qe` then `LPS_EXCHANGE`, `RENORMD`; else
`Chigh = Chigh − Qe` and, if `A AND 0x8000 = 0`, `MPS_EXCHANGE`, `RENORMD`, else `D = MPS(CX)`. -/
def decode (s : State) (cxs : Contexts) (cx : Nat) : Bool × State × Contexts :=
  let st := cxs.get cx
  let qe := (qeAt st.index).qe
  let A := (s.A - qe) % 0x10000
  if s.chigh < qe then
    let (d, A, st) := lpsExchange A st
    (d, renormd { s with A }, cxs.put cx st)
  else
    let C := (s.chigh - qe) * 0x10000 + s.C % 0x10000
    let s := { s with A, C }
    if bit15 A then
      (st.mps, s, cxs)
    else
      let (d, st) := mpsExchange A st
      (d, renormd s, cxs.put cx st)

/-- Decode one decision per context in `cxList`, in order. -/
def decodeMany (s : State) (cxs : Contexts) : List Nat → List Bool × State × Contexts
  | [] => ([], s, cxs)
  | cx :: rest =>
    let (d, s, cxs) := decode s cxs cx
    let (ds, s, cxs) := decodeMany s cxs rest
    (d :: ds, s, cxs)

/-- Initialise on `data` and decode one decision per context in `cxList`, context `k`
starting in state `inits[k]`. -/
def decodeAll (data : List UInt8) (inits : List Nat) (cxList : List Nat) : List Bool :=
  (decodeMany (initdec data) (initContexts inits) cxList).1

/-- The JBIG2 entry point: initialise on `data`, reset `n` contexts (E.3.7) and decode one
decision per context in `cxList`. -/
def decodeFresh (data : List UInt8) (n : Nat) (cxList : List Nat) : List Bool :=
  (decodeMany (initdec data) (freshContexts n) cxList).1

/-- `decodeFresh` is `decodeAll` with `n` contexts starting at row 0. -/
theorem decodeFresh_eq_decodeAll (data : List UInt8) (n : Nat) (cxList : List Nat) :
    decodeFresh data n cxList = decodeAll data (List.replicate n 0) cxList := by
  simp only [decodeFresh, decodeAll, freshContexts_eq_initContexts]

/-! ## Range invariants -/

/-- Every row of Table E.1 has `0 < Qe ≤ 0x5601`. -/
theorem qe_bounds : ∀ e ∈ qeTable, 0 < e.qe ∧ e.qe ≤ 0x5601 := by decide

/-- Every `Qe` value (including the default row) lies in `(0, 0x5601]`. -/
theorem qeAt_qe_bounds (i : Nat) : 0 < (qeAt i).qe ∧ (qeAt i).qe ≤ 0x5601 := by
  unfold qeAt
  rw [List.getD_eq_getElem?_getD]
  cases h : qeTable[i]? with
  | none => decide
  | some e => exact qe_bounds e (List.mem_of_getElem? h)

/-- `bit15 a` is `0x8000 ≤ a` for a 16-bit `a`. -/
theorem bit15_iff (a : Nat) (h : a < 0x10000) : bit15 a = true ↔ 0x8000 ≤ a := by
  simp only [bit15, beq_iff_eq]; omega

/-- `BYTEIN` does not touch `A`. -/
@[simp] theorem bytein_A (s : State) : (bytein s).A = s.A := by
  unfold bytein; split <;> (try split) <;> rfl

/-- `C` stays a 32-bit value after `BYTEIN`. -/
theorem bytein_C_lt (s : State) : (bytein s).C < 0x100000000 := by
  unfold bytein; split <;> (try split) <;> exact Nat.mod_lt _ (by decide)

/-- `CT ≤ 8` after `BYTEIN`. -/
theorem bytein_CT_le (s : State) : (bytein s).CT ≤ 8 := by
  unfold bytein; split <;> (try split) <;> simp

/-- `BYTEIN` advances the byte pointer by at most one. -/
theorem bytein_pos_le (s : State) : (bytein s).pos ≤ s.pos + 1 := by
  unfold bytein; split <;> (try split) <;> simp

/-- `BYTEIN` keeps the data. -/
@[simp] theorem bytein_data (s : State) : (bytein s).data = s.data := by
  unfold bytein; split <;> (try split) <;> rfl

/-- The `A` register after one `RENORMD` body. -/
theorem renormStep_A (s : State) : (renormStep s).A = s.A * 2 % 0x10000 := by
  unfold renormStep; split <;> simp

/-- Generalised fuel lemma for `renormLoop`. -/
theorem renormLoop_bit15 (n : Nat) (s : State) (h0 : 0 < s.A) (h1 : s.A < 0x8000)
    (hn : 0x8000 ≤ s.A * 2 ^ n) :
    0x8000 ≤ (renormLoop n s).A ∧ (renormLoop n s).A < 0x10000 := by
  induction n generalizing s with
  | zero => simp at hn; omega
  | succ n ih =>
    have hA : (renormStep s).A = s.A * 2 := by rw [renormStep_A]; omega
    simp only [renormLoop]
    split
    · rename_i hb
      rw [bit15_iff _ (by omega)] at hb
      omega
    · rename_i hb
      rw [bit15_iff _ (by omega)] at hb
      apply ih _ (by omega) (by omega)
      rw [hA, Nat.mul_assoc, ← Nat.pow_succ']
      exact hn

/-- `renormd_fuel_suffices`: entered with `0 < A < 0x8000`, the 16-iteration `RENORMD`
exits through its loop test (`A AND 0x8000 ≠ 0`) and leaves a 16-bit `A ≥ 0x8000`. -/
theorem renormd_fuel_suffices (s : State) (h0 : 0 < s.A) (h1 : s.A < 0x8000) :
    0x8000 ≤ (renormd s).A ∧ (renormd s).A < 0x10000 := by
  apply renormLoop_bit15 _ _ h0 h1
  show 0x8000 ≤ s.A * 2 ^ 16
  omega

/-- `LPS_EXCHANGE` always sets `A = Qe(I(CX))`. -/
@[simp] theorem lpsExchange_A (A : Nat) (st : CxState) :
    (lpsExchange A st).2.1 = (qeAt st.index).qe := by
  simp only [lpsExchange]; split <;> rfl

/-- `DECODE` keeps `A` in `[0x8000, 0x10000)`. -/
theorem decode_A_range (s : State) (cxs : Contexts) (cx : Nat)
    (h0 : 0x8000 ≤ s.A) (h1 : s.A < 0x10000) :
    0x8000 ≤ (decode s cxs cx).2.1.A ∧ (decode s cxs cx).2.1.A < 0x10000 := by
  have hq := qeAt_qe_bounds (cxs.get cx).index
  unfold decode
  simp only
  split
  · -- LPS path: A = Qe
    apply renormd_fuel_suffices <;> simp <;> omega
  · split
    · rename_i hb
      simp only
      rw [bit15_iff _ (by omega)] at hb
      omega
    · rename_i hb
      rw [bit15_iff _ (by omega)] at hb
      apply renormd_fuel_suffices <;> simp <;> omega

/-- `DECODE` keeps the number of contexts. -/
@[simp] theorem decode_length (s : State) (cxs : Contexts) (cx : Nat) :
    (decode s cxs cx).2.2.length = cxs.length := by
  unfold decode
  simp only
  split
  · simp
  · split <;> simp

/-! ## Test vector (T.88 Annex H.2) -/

/-- Encoded bytes of the T.88 H.2 test sequence (the T.800 `FLUSH` output followed by the
`0xFF 0xAC` that T.88's `FLUSH` appends). -/
def t88Encoded : List UInt8 :=
  [0x84, 0xC7, 0x3B, 0xFC, 0xE1, 0xA1, 0x43, 0x04, 0x02, 0x20, 0x00, 0x00, 0x41, 0x0D, 0xBB,
   0x86, 0xF4, 0x31, 0x7F, 0xFF, 0x88, 0xFF, 0x37, 0x47, 0x1A, 0xDB, 0x6A, 0xDF, 0xFF, 0xAC]

/-- The 256-bit source data of the T.88 H.2 test sequence (bytes, MSB first). -/
def t88Data : List UInt8 :=
  [0x00, 0x02, 0x00, 0x51, 0x00, 0x00, 0x00, 0xC0, 0x03, 0x52, 0x87, 0x2A, 0xAA, 0xAA, 0xAA,
   0xAA, 0x82, 0xC0, 0x20, 0x00, 0xFC, 0xD7, 0x9E, 0xF6, 0xBF, 0x7F, 0xED, 0x90, 0x4F, 0x46,
   0xA3, 0xBF]

/-- Bits of a byte list, MSB first. -/
def bitsOf (bs : List UInt8) : List Bool :=
  bs.flatMap fun b => (List.range 8).reverse.map fun i => (b.toNat / 2 ^ i) % 2 == 1

/- H.2: one context, reset to `I = 0`, `MPS = 0`, 256 decisions. -/
#guard decodeFresh t88Encoded 1 (List.replicate 256 0) = bitsOf t88Data
#guard decodeAll t88Encoded [0] (List.replicate 256 0) = bitsOf t88Data
/- The context count does not matter as long as the index is below it. -/
#guard decodeFresh t88Encoded 65536 (List.replicate 256 65535) = bitsOf t88Data
/- Out-of-range reads see `CxState.init` but writes are dropped, so a context index past
the count decodes as a context that is reset before every decision. Since the first decision
of H.2 is 0 = MPS, this differs from the real sequence only later. -/
#guard (decodeFresh t88Encoded 0 (List.replicate 256 0)).take 1 = (bitsOf t88Data).take 1
#guard decodeFresh t88Encoded 0 (List.replicate 256 0) ≠ bitsOf t88Data

/-! ## Cross-check: the Annex G "software conventions" decoder

T.88 Annex G replaces Figures E.20, E.15 and E.19 by a variant whose `C` register holds the
complement of the Annex E register (Figures G.1–G.3, as transcribed in [S]; [J] and [H]
implement the same). It is written out here, private, only to check by evaluation that it
yields the same decisions as `decode`: on the H.2 sequence and on pseudo-random data with
several contexts. -/

/-- Annex G `BYTEIN` (Figure G.3): complemented byte insertion (wrapping in 32 bits). -/
private def byteinG (s : State) : State :=
  if byteAt s.data s.pos = 0xFF then
    if byteAt s.data (s.pos + 1) > 0x8F then
      { s with CT := 8 }
    else
      let bp := s.pos + 1
      { s with pos := bp,
               C := (s.C + 0x100000000 + 0xFE00 - byteAt s.data bp * 0x200) % 0x100000000,
               CT := 7 }
  else
    let bp := s.pos + 1
    { s with pos := bp, C := (s.C + 0xFF00 - byteAt s.data bp * 0x100) % 0x100000000, CT := 8 }

/-- Annex G `INITDEC` (Figure G.1): `C = (B XOR 0xFF) << 16`, then as Figure E.20. -/
private def initdecG (data : List UInt8) : State :=
  let s : State := { C := (0xFF - byteAt data 0) * 0x10000, A := 0, CT := 0, pos := 0, data }
  let s := byteinG s
  { s with C := s.C * 0x80 % 0x100000000, CT := s.CT - 7, A := 0x8000 }

/-- `RENORMD` (Figure E.18) over the Annex G `BYTEIN`. -/
private def renormLoopG : Nat → State → State
  | 0, s => s
  | fuel + 1, s =>
    let s := if s.CT = 0 then byteinG s else s
    let s := { s with A := s.A * 2 % 0x10000, C := s.C * 2 % 0x100000000, CT := s.CT - 1 }
    if bit15 s.A then s else renormLoopG fuel s

/-- Annex G `DECODE` (Figure G.2): `A = A − Qe`; `Chigh < A`: MPS path (`MPS_EXCHANGE` and
`RENORMD` if `A AND 0x8000 = 0`, else `D = MPS(CX)`); else `Chigh = Chigh − A`,
`LPS_EXCHANGE`, `RENORMD`. -/
private def decodeG (s : State) (cxs : Contexts) (cx : Nat) : Bool × State × Contexts :=
  let st := cxs.get cx
  let qe := (qeAt st.index).qe
  let A := (s.A - qe) % 0x10000
  if s.chigh < A then
    let s := { s with A }
    if bit15 A then
      (st.mps, s, cxs)
    else
      let (d, st) := mpsExchange A st
      (d, renormLoopG renormFuel s, cxs.put cx st)
  else
    let C := (s.chigh - A) * 0x10000 + s.C % 0x10000
    let (d, A, st) := lpsExchange A st
    (d, renormLoopG renormFuel { s with A, C }, cxs.put cx st)

/-- `decodeMany` over `decodeG`. -/
private def decodeManyG (s : State) (cxs : Contexts) : List Nat → List Bool
  | [] => []
  | cx :: rest =>
    let (d, s, cxs) := decodeG s cxs cx
    d :: decodeManyG s cxs rest

/-- A linear congruential byte generator (test data only). -/
private def lcgBytes : Nat → Nat → List UInt8
  | 0, _ => []
  | n + 1, x =>
    let x := (x * 1103515245 + 12345) % 0x80000000
    UInt8.ofNat (x / 0x10000) :: lcgBytes n x

/-- Annex E and Annex G decoders agree on `data` for the context sequence `cxList` over `n`
fresh contexts. -/
private def agreeEG (data : List UInt8) (n : Nat) (cxList : List Nat) : Bool :=
  decodeFresh data n cxList == decodeManyG (initdecG data) (freshContexts n) cxList

#guard decodeManyG (initdecG t88Encoded) (freshContexts 1) (List.replicate 256 0)
  = bitsOf t88Data
#guard (List.range 8).all fun seed =>
  agreeEG (lcgBytes 64 seed) 5 ((List.range 600).map (· * 7 % 5))
/- Data with many `0xFF` bytes and markers (`0xFF` followed by a byte above `0x8F`). -/
#guard (List.range 8).all fun seed =>
  agreeEG ((lcgBytes 64 seed).map fun b => if b < 0x60 then 0xFF else b) 3
    ((List.range 600).map (· % 3))

end JBIG2.Spec.MQ
