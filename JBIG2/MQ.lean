import JBIG2.Bytes
import JBIG2Spec.MQ

/-!
# The fast MQ arithmetic decoder (T.88 Annex E, Annex G)

Plan.md §4 (C2), §5.2 "Arithmetic coder and integers", §6 items 1 and 4, §10 "The MQ coder
is ported, not depended on".

A port of jpeg2000-lean@e8114f5 `JPEG2000/MQ.lean` in its post-speed-phase form (the
allocation-free `Dec.step` of its task 8.2a) into the namespace `JBIG2.MQ`. Task 2.5 ported
`Spec/MQEquiv.lean` and `Spec/MQTable.lean`
by renaming the prefix. What changed: the Tier-1 context helpers (`tier1Inits`,
`tier1Contexts`) are gone; `freshContexts n` (T.88 E.3.7: `n` contexts reset to `I = 0`,
`MPS = 0`), `decodeFresh` and `Dec.ofReader` (a decoder over the remaining bytes of a
`JBIG2.Reader`) are new. The decoder is the Annex E form of the specification
`JBIG2.Spec.MQ` (`JBIG2Spec/MQ.lean`), with the same control structure so that C2 is a
step-by-step simulation; T.88 Annex G's "software conventions" decoder (complemented `C`)
yields the same decisions (checked in `JBIG2Spec/MQ.lean`).

* Table E.1 (`rows`, 47 packed entries) and the derived 256-entry transition table `qeTab`
  indexed by a packed context byte;
* E.3.1 — the registers `C`, `A`, `CT` are `UInt32`, the byte pointer `BP` is `pos` (`Dec`);
* E.3.4 `BYTEIN` (Figure E.19) — `bytein`;
* E.3.5 `INITDEC` (Figure E.20) — `Dec.init`;
* E.3.3 `RENORMD` (Figure E.18) — `renormLoop`/`renormd`, a do-while loop with fuel 16
  (`Spec.MQ.renormFuel`), iteration for iteration the spec's loop;
* E.3.2 `DECODE` (Figure E.15) with `MPS_EXCHANGE` (E.16) and `LPS_EXCHANGE` (E.17) —
  `step` (+ `renormS`, `RENORMD` on unboxed registers) and `decode`;
* E.3.7 — `freshContexts`.

## Correspondence with `JBIG2.Spec.MQ` (for C2)

* `c.toNat = C`, `a.toNat = A`, `ct.toNat = CT`, `pos - start = BP` and the spec's `data` is
  the segment `data[start, stop)` as a list.
* `UInt32` addition and left shift wrap modulo `2^32`: exactly the spec's `% 0x100000000`.
  The `A` shift is masked with `0xFFFF` (the spec's `% 0x10000`).
* `A − Qe` is computed without a mask: under the invariant `0x8000 ≤ A < 0x10000`
  (`Spec.MQ.decode_A_range`) and `Qe ≤ 0x5601` (`Spec.MQ.qe_bounds`) it neither wraps nor
  exceeds 16 bits, so it equals the spec's `(A − Qe) % 0x10000`.
* `Chigh = C >>> 16`; on the MPS path `C − (Qe <<< 16)` equals the spec's
  `(Chigh − Qe) · 2^16 + Clow` because `Chigh ≥ Qe` there.
* `byteAt` returns `0xFF` at and past `stop`, like `Spec.MQ.byteAt` past the end of the list:
  past the end every `BYTEIN` sees a marker (`0xFF` followed by `0xFF > 0x8F`), adds `0xFF00`
  and does not advance, i.e. feeds 1-bits forever (as SerenityOS and hayro-jbig2; jbig2dec
  differs only on data without a terminating marker).
* A context is one byte `index <<< 1 ||| mps` (`index < 47`). `qeTab[s]` holds
  `Qe <<< 16 ||| nmpsByte <<< 8 ||| nlpsByte` where `nmpsByte = NMPS <<< 1 ||| mps` and
  `nlpsByte = NLPS <<< 1 ||| (mps XOR SWITCH)`: the whole context update of Figures E.16/E.17
  is one table read. Bytes with `index ≥ 47` map to row 0 of Table E.1, like
  `Spec.MQ.qeAt`.
* **Context store.** The contexts are a `ByteArray` of any size `n` (2¹⁶ for a generic region,
  2¹³ for refinement, 512 per `IAx` procedure, `2^SBSYMCODELEN` for `IAID`; nothing is
  bounded by 2¹⁶). Indexing is total and mirrors `Spec.MQ.Contexts` exactly: a context index
  `≥ n` reads state byte `0` (= `Spec.MQ.CxState.init`, `Spec.MQ.Contexts.get_of_length_le`)
  and is not written (`Spec.MQ.Contexts.put_of_length_le`). So the fast decoder equals the
  spec on every input, including out-of-range indices, and C2 needs no side condition on
  the context sequence. The relation for 2.5 is jpeg2000-lean's
  `CxRel cx cxs := cx.size = cxs.length ∧ ∀ k, stateOf (ctxGet cx k) = cxs.get k`; it holds
  initially by `freshContexts_size` and `ctxGet_freshContexts`.

Bounded reads: every byte read is guarded by `pos < stop ≤ data.size` (the proof is carried in
`Dec`), so the compiled code has no other bounds checks; `Dec.ofReader` takes the range
`[pos, stop)` of a `JBIG2.Reader`. No `Nat` shift, power or product is evaluated on the hot
path.

## Allocation-free decisions

`decode` returns `Bool × Dec`, but it is an `@[inline]` wrapper around `step`, which stores
the decision in the field `bit`: the pair is built and taken apart at each call site, so the
compiler removes it. The inlined `step` returns immediately when `DECODE` needs neither an
exchange nor `RENORMD`. Only the exchange paths call `renormS`, which shifts local
`UInt32`/`Nat` registers and updates the context array once on exit. Each path updates a
uniquely owned `Dec` in place. `renormStep`/`renormLoop`/`renormd` stay as the flowchart
reference for `Spec.MQEquiv.renormS_eq` and `Spec.MQEquiv.step_eq_ref`.
-/

namespace JBIG2.MQ

/-! ## Table E.1 -/

/-- T.88 Table E.1 (= T.800 Table C.2), row `i` packed as
`Qe <<< 16 ||| NMPS <<< 8 ||| NLPS <<< 1 ||| SWITCH`. -/
def rows : Array UInt32 := #[
  0x56010103, 0x3401020c, 0x18010312, 0x0AC10418, 0x0521053a, 0x02212642, 0x5601070d,
  0x5401081c, 0x4801091c, 0x38010a1c, 0x30010b22, 0x24010c24, 0x1C010d28, 0x16011d2a,
  0x56010f1d, 0x5401101c, 0x5101111e, 0x48011220, 0x38011322, 0x34011424, 0x30011526,
  0x28011626, 0x24011728, 0x2201182a, 0x1C01192c, 0x18011a2e, 0x16011b30, 0x14011c32,
  0x12011d34, 0x11011e36, 0x0AC11f38, 0x09C1203a, 0x08A1213c, 0x0521223e, 0x04412340,
  0x02A12442, 0x02212544, 0x01412646, 0x01112748, 0x0085284a, 0x0049294c, 0x00252a4e,
  0x00152b50, 0x00092c52, 0x00052d54, 0x00012d56, 0x56012e5c ]

/-- Row `i` of `rows` (row 0 past the end, as `Spec.MQ.qeAt`). -/
def row (i : Nat) : UInt32 :=
  if h : i < rows.size then rows[i] else 0x56010103

/-- The transition entry for packed context byte `s = index <<< 1 ||| mps`:
`Qe <<< 16 ||| nmpsByte <<< 8 ||| nlpsByte` (see the module doc). -/
def mkEntry (s : Nat) : UInt32 :=
  let r := row (s / 2)
  let mps : UInt32 := if s % 2 = 1 then 1 else 0
  let qe := r >>> 16
  let nmps := (r >>> 8) &&& 0xFF
  let nlps := (r >>> 1) &&& 0x7F
  let sw := r &&& 1
  (qe <<< 16) ||| (((nmps <<< 1) ||| mps) <<< 8) ||| ((nlps <<< 1) ||| (mps ^^^ sw))

/-- The 256-entry transition table indexed by a packed context byte (computed once). -/
def qeTab : Array UInt32 := Array.ofFn (n := 256) fun i => mkEntry i.val

/-- `qeTab` has 256 entries, so every byte indexes it. -/
theorem qeTab_size : qeTab.size = 256 := Array.size_ofFn

/-- Table entry for context byte `s` (no bounds check: `qeTab_size`). -/
@[inline] def entry (s : UInt8) : UInt32 :=
  qeTab[s.toNat]'(by rw [qeTab_size]; exact UInt8.toNat_lt s)

/-! ## Contexts (E.2.4, E.3.7) -/

/-- Pack a context state: `index <<< 1 ||| mps` (meaningful for `index < 128`). -/
def packCx (index : Nat) (mps : Bool) : UInt8 :=
  (index * 2 + if mps then 1 else 0).toUInt8

/-- Context array with context `k` in state `inits[k]`, `MPS = 0` (as `Spec.MQ.initContexts`). -/
def initContexts (inits : List Nat) : ByteArray :=
  ⟨(inits.map fun i => packCx i false).toArray⟩

/-- `n` contexts, all reset to `I = 0`, `MPS = 0` (T.88 E.3.7; as `Spec.MQ.freshContexts`).
Any `n`: JBIG2 uses 2¹⁶ (generic), 2¹³ (refinement), 512 (`IAx`), `2^SBSYMCODELEN` (`IAID`). -/
def freshContexts (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

/-- `freshContexts n` has `n` contexts. -/
theorem freshContexts_size (n : Nat) : (freshContexts n).size = n := by
  simp [freshContexts, ByteArray.size]

/-- State byte of context `i` (`0`, i.e. `I = 0`, `MPS = 0`, out of range, as
`Spec.MQ.Contexts.get`). -/
@[inline] def ctxGet (cx : ByteArray) (i : Nat) : UInt8 :=
  if h : i < cx.size then cx.get i h else 0

/-- Write the state byte of context `i` (no-op out of range, as `Spec.MQ.Contexts.put`). -/
@[inline] def ctxSet (cx : ByteArray) (i : Nat) (v : UInt8) : ByteArray :=
  if h : i < cx.size then cx.set i v h else cx

/-- Every context of `freshContexts n` (and every index past the end) reads state byte `0`. -/
theorem ctxGet_freshContexts (n k : Nat) : ctxGet (freshContexts n) k = 0 := by
  unfold ctxGet
  split
  · simp [freshContexts, ByteArray.get]
  · rfl

/-- `freshContexts n` is `initContexts` of `n` zeros. -/
theorem freshContexts_eq_initContexts (n : Nat) :
    freshContexts n = initContexts (List.replicate n 0) := by
  simp [freshContexts, initContexts, List.map_replicate, packCx]

/-! ## Decoder state (E.3.1) -/

/-- MQ decoder state: the segment `data[start, stop)` (bytes at or past `stop` read as
`0xFF`), the byte pointer `pos`, registers `C`, `A`, `CT` and the context array `cx` (one
packed byte per context). -/
structure Dec where
  /-- The buffer holding the segment. -/
  data : ByteArray
  /-- End of the segment (exclusive). -/
  stop : Nat
  /-- The segment end lies within the buffer. -/
  stop_le : stop ≤ data.size
  /-- Byte pointer `BP` (absolute index into `data`). -/
  pos : Nat
  /-- Code register `C`. -/
  c : UInt32
  /-- Interval register `A`. -/
  a : UInt32
  /-- Bit counter `CT`. -/
  ct : UInt32
  /-- Context states, `index <<< 1 ||| mps` per context. -/
  cx : ByteArray
  /-- The last decoded decision (written by `step`, so that `decode` returns its decision
  without allocating a pair; not part of the Annex E state). -/
  bit : Bool := false

namespace Dec

/-- Byte `i` of the segment; `0xFF` at or past `stop` (as `Spec.MQ.byteAt`). -/
@[inline] def byteAt (d : Dec) (i : Nat) : UInt32 :=
  if h : i < d.stop then (d.data.get i (Nat.lt_of_lt_of_le h d.stop_le)).toUInt32 else 0xFF

/-! ## BYTEIN (E.3.4, Figure E.19) -/

/-- `BYTEIN` (Figure E.19): a marker (`0xFF` followed by a byte `> 0x8F`) feeds `0xFF00`
without advancing; a `0xFF` otherwise is followed by a 7-bit (stuffed) byte; else 8 bits. -/
@[inline] def bytein (d : Dec) : Dec :=
  if d.byteAt d.pos = 0xFF then
    if d.byteAt (d.pos + 1) > 0x8F then
      { d with c := d.c + 0xFF00, ct := 8 }
    else
      let bp := d.pos + 1
      { d with pos := bp, c := d.c + (d.byteAt bp <<< 9), ct := 7 }
  else
    let bp := d.pos + 1
    { d with pos := bp, c := d.c + (d.byteAt bp <<< 8), ct := 8 }

/-! ## INITDEC (E.3.5, Figure E.20) -/

/-- `INITDEC` (Figure E.20) on the segment `data[start, stop)` (`stop` is clamped to
`data.size`) with context array `cx`. -/
def init (data : ByteArray) (start stop : Nat) (cx : ByteArray) : Dec :=
  let d : Dec := { data, stop := min stop data.size, stop_le := Nat.min_le_right _ _,
                   pos := start, c := 0, a := 0, ct := 0, cx }
  let d := { d with c := d.byteAt start <<< 16 }
  let d := d.bytein
  { d with c := d.c <<< 7, ct := d.ct - 7, a := 0x8000 }

/-- `INITDEC` on the remaining bytes `[r.pos, r.stop)` of a reader (the coded data of a
region, for instance), with context array `cx`. The reader itself is not advanced: the MQ
decoder consumes its range to the end (past it, 1-bits). -/
def ofReader (r : JBIG2.Reader) (cx : ByteArray) : Dec := init r.data r.pos r.stop cx

/-! ## RENORMD (E.3.3, Figure E.18) -/

/-- One pass of the `RENORMD` body: `if CT = 0 then BYTEIN`; `A <<= 1`; `C <<= 1`; `CT −= 1`. -/
@[inline] def renormStep (d : Dec) : Dec :=
  let d := if d.ct = 0 then d.bytein else d
  { d with a := (d.a <<< 1) &&& 0xFFFF, c := d.c <<< 1, ct := d.ct - 1 }

/-- The `RENORMD` do-while loop with fuel: run the body, stop once `A AND 0x8000 ≠ 0`. -/
def renormLoop : Nat → Dec → Dec
  | 0, d => d
  | fuel + 1, d =>
    let d := renormStep d
    if d.a &&& 0x8000 != 0 then d else renormLoop fuel d

/-- `RENORMD` (Figure E.18), fuel 16 (`Spec.MQ.renormd_fuel_suffices`). -/
@[inline] def renormd (d : Dec) : Dec := renormLoop 16 d

/-! ## DECODE (E.3.2, Figures E.15–E.17) -/

/-- The end of `DECODE` on unboxed registers: `RENORMD` (`renormLoop`) run on `A = a`,
`C = c`, `CT = ct`, `BP = pos` held in local variables, followed by the one record update of
the decision: the registers, context `i` := `ns`, `bit` := the decision. With fuel `0` it is
just the update. A uniquely owned `d` is updated in place (no allocation), and the loop
never touches the record (equal to `renormLoop` on the updated record: jpeg2000-lean's
`JBIG2.Spec.MQEquiv.renormS_eq`). -/
def renormS (d : Dec) (i : Nat) (ns : UInt8) (bit : Bool) :
    Nat → UInt32 → UInt32 → UInt32 → Nat → Dec
  | 0, a, c, ct, pos => { d with a, c, ct, pos, cx := ctxSet d.cx i ns, bit }
  | fuel + 1, a, c, ct, pos =>
    let a := (a <<< 1) &&& 0xFFFF
    if ct == 0 then
      -- `BYTEIN` (Figure E.19) on the local registers, then `C <<= 1`, `CT −= 1`
      let b0 := d.byteAt pos
      let b1 := d.byteAt (pos + 1)
      let c := if b0 == 0xFF then (if b1 > 0x8F then c + 0xFF00 else c + (b1 <<< 9))
        else c + (b1 <<< 8)
      let ct : UInt32 := if b0 == 0xFF && !(b1 > 0x8F) then 6 else 7
      let pos := if b0 == 0xFF && b1 > 0x8F then pos else pos + 1
      if a &&& 0x8000 != 0 then { d with a, c := c <<< 1, ct, pos, cx := ctxSet d.cx i ns, bit }
      else renormS d i ns bit fuel a (c <<< 1) ct pos
    else
      -- `A <<= 1`; `C <<= 1`; `CT −= 1`; loop while `A AND 0x8000 = 0`
      if a &&& 0x8000 != 0 then
        { d with a, c := c <<< 1, ct := ct - 1, pos, cx := ctxSet d.cx i ns, bit }
      else renormS d i ns bit fuel a (c <<< 1) (ct - 1) pos

/-- Record update for a decision needing no exchange or renormalization. Keeping
this update out of line lets the compiler reuse a unique decoder without incrementing
and decrementing references to the unchanged buffer and contexts. -/
@[noinline] def fastMps (d : Dec) (a c : UInt32) (bit : Bool) : Dec :=
  { d with a, c, bit }

/-- Start the scalar loop on an exchange. Reading the byte position here keeps
its reference-count operations off the fast MPS path in the generated code. -/
@[noinline] def renormExchange (d : Dec) (i : Nat) (ns : UInt8) (bit : Bool)
    (a c : UInt32) : Dec :=
  renormS d i ns bit 16 a c d.ct d.pos

/-- `DECODE` (Figure E.15) in context `i`, the decision stored in `bit`.

`A = A − Qe`; if `Chigh < Qe`: `LPS_EXCHANGE` (E.17) then `RENORMD`; else `Chigh −= Qe` and,
if `A AND 0x8000 = 0`, `MPS_EXCHANGE` (E.16) then `RENORMD`, else `D = MPS(CX)`.

The fast MPS path updates only `A`, `C` and the decision. It leaves the context unchanged
without passing through `renormS` or writing to the context store. On an exchange, `swap`
selects the LPS transition and `renormS` runs with fuel 16. `Spec.MQEquiv.step_eq_ref`
proves equality to the flowchart `stepRef`. -/
@[inline] def step (d : Dec) (i : Nat) : Dec :=
  let s := ctxGet d.cx i
  let e := entry s
  let qe := e >>> 16
  let mps := s &&& 1 != 0
  let a := d.a - qe
  let lps := d.c >>> 16 < qe
  let fast := !lps && a &&& 0x8000 != 0
  let c := d.c - (qe <<< 16)
  if fast then
    fastMps d a c mps
  else
    let swap := lps != (a < qe)
    let ns := if swap then e.toUInt8 else (e >>> 8).toUInt8
    renormExchange d i ns (if swap then !mps else mps)
      (if lps then qe else a) (if lps then d.c else c)

/-- `DECODE` (Figure E.15): decode one decision in context `i` (`step`, then read `bit`;
inlined, so the pair is never built at run time). Any `i`: an index `≥ cx.size` decodes as
a context in state `0` and leaves the contexts unchanged, as the spec. -/
@[inline] def decode (d : Dec) (i : Nat) : Bool × Dec :=
  let d := d.step i
  (d.bit, d)

/-- Decode one decision per context in `cxs`, in order. -/
def decodeList (d : Dec) : List Nat → List Bool × Dec
  | [] => ([], d)
  | i :: rest =>
    let (b, d) := d.decode i
    let (bs, d) := decodeList d rest
    (b :: bs, d)

end Dec

/-- Initialise on `data` and decode one decision per context in `cxList` (the analogue of
`Spec.MQ.decodeAll`, contexts initialised from `inits`). -/
def decodeAll (data : ByteArray) (inits : List Nat) (cxList : List Nat) : List Bool :=
  ((Dec.init data 0 data.size (initContexts inits)).decodeList cxList).1

/-- The JBIG2 entry point (analogue of `Spec.MQ.decodeFresh`): initialise on `data`, reset
`n` contexts (E.3.7) and decode one decision per context in `cxList`. -/
def decodeFresh (data : ByteArray) (n : Nat) (cxList : List Nat) : List Bool :=
  ((Dec.init data 0 data.size (freshContexts n)).decodeList cxList).1

/-! ## Checks (T.88 Annex H.2; fast = spec) -/

/-- A list of bytes as a `ByteArray` (test data only). -/
private def bytesOf (l : List UInt8) : ByteArray := ⟨l.toArray⟩

/- H.2: one context, 256 decisions; any context count above the index used. -/
#guard decodeFresh (bytesOf Spec.MQ.t88Encoded) 1 (List.replicate 256 0)
  = Spec.MQ.bitsOf Spec.MQ.t88Data
#guard decodeAll (bytesOf Spec.MQ.t88Encoded) [0] (List.replicate 256 0)
  = Spec.MQ.bitsOf Spec.MQ.t88Data
#guard decodeFresh (bytesOf Spec.MQ.t88Encoded) 65536 (List.replicate 256 65535)
  = Spec.MQ.bitsOf Spec.MQ.t88Data
/- An out-of-range index behaves as the spec's (state 0 read, write dropped). -/
#guard decodeFresh (bytesOf Spec.MQ.t88Encoded) 0 (List.replicate 256 0)
  = Spec.MQ.decodeFresh Spec.MQ.t88Encoded 0 (List.replicate 256 0)
/- H.2 as a segment inside a larger buffer (bytes before `start` and after `stop`). -/
#guard (((Dec.init (bytesOf ([0x12, 0x34] ++ Spec.MQ.t88Encoded ++ [0x00, 0x00])) 2
    (2 + Spec.MQ.t88Encoded.length) (freshContexts 1)).decodeList
    (List.replicate 256 0)).1) = Spec.MQ.bitsOf Spec.MQ.t88Data

/- The same through `Dec.ofReader` on a reader over the whole buffer. -/
#guard ((Dec.ofReader (JBIG2.Reader.ofByteArray (bytesOf Spec.MQ.t88Encoded))
    (freshContexts 1)).decodeList (List.replicate 256 0)).1 = Spec.MQ.bitsOf Spec.MQ.t88Data

/-- A linear congruential byte generator (test data only). -/
private def lcgBytes : Nat → Nat → List UInt8
  | 0, _ => []
  | n + 1, x =>
    let x := (x * 1103515245 + 12345) % 0x80000000
    UInt8.ofNat (x / 0x10000) :: lcgBytes n x

/-- Fast and spec decoders agree on `data` for `cxList` over `n` fresh contexts. -/
private def agree (data : List UInt8) (n : Nat) (cxList : List Nat) : Bool :=
  decodeFresh (bytesOf data) n cxList == Spec.MQ.decodeFresh data n cxList

/- Random streams, several context counts (indices up to and past the count). -/
#guard (List.range 6).all fun seed =>
  [0, 1, 3, 7, 512].all fun n => agree (lcgBytes 48 seed) n ((List.range 500).map (· * 7 % 9))
/- Many `0xFF` bytes and markers (`0xFF` followed by a byte above `0x8F`). -/
#guard (List.range 6).all fun seed =>
  agree ((lcgBytes 48 seed).map fun b => if b < 0x60 then 0xFF else b) 5
    ((List.range 500).map (· % 5))
/- Data shorter than the decisions: past the end the decoder is fed 1-bits, as the spec. -/
#guard (List.range 4).all fun seed => agree (lcgBytes 3 seed) 2 ((List.range 300).map (· % 2))
#guard agree [] 1 (List.replicate 100 0)
/- A large context store (2¹⁶) with scattered indices. -/
#guard agree (lcgBytes 40 11) 65536 ((List.range 400).map (· * 40503 % 65536))

end JBIG2.MQ
