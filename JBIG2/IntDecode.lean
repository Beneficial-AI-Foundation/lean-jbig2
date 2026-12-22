import JBIG2.MQ
import JBIG2Spec.IntCode
import JBIG2Encode.IntCode

/-!
# Fast arithmetic integer and symbol-ID decoders (T.88 Annex A)

Plan.md §4 (C3), §5.2 "Arithmetic coder and integers", §6 (performance).

The `IAx` integer procedures (A.2, Figure A.1, Table A.1) and the `IAID` symbol-ID procedure
(A.3) on top of the fast MQ decoder `JBIG2.MQ.Dec`. The executable specification is
`JBIG2.Spec.IntCode`; see its module doc for the procedures and for the **secondary-source
caveat**: the T.88 text was not available, the procedures were read from SerenityOS, jbig2dec
and hayro-jbig2 (`docs/standard.md` §1.2). Re-check against the T.88 text when it is obtained.

## Several context sets on one arithmetic stream

A text region interleaves up to thirteen `IAx` procedures and one `IAID` procedure on **one**
MQ stream, each with its own contexts (a symbol dictionary adds the generic and refinement
contexts). The fast MQ decoder keeps its contexts in one `ByteArray` inside `Dec`
(`JBIG2/MQ.lean`, unchanged). Design: **one `Dec` whose `cx` concatenates every context set at
a fixed offset**; each decoder here takes the offset `off` of its set and reads context
`off + k` where the spec procedure reads context `k` of its own list. The standard layout is
`IAxKind.offset` (`IAx` kind `t` at `t.index · 512`) and `iaidOffset = 13 · 512` (the `IAID`
set, `2^len` contexts), `intContextsSize len` in all; a caller that also needs generic or
refinement contexts puts them at `intContextsSize len` onwards (or shifts everything by a base).

## Fixed width

`PREV` of `IAx` is a `UInt32` (it stays below 512); the value bits accumulate in a `UInt64`
(at most 32 bits, plus an offset of at most 4436); `PREV` of `IAID` is a `UInt64`. No `Nat`
shift or power is on the hot path. The `IAx` result is returned as `Option Int` (`none` = OOB)
for the API; `decodeIAx_bound` proves `|v| ≤ 4436 + 2³² − 1` (`Spec.IntCode.maxMagnitude`),
`decodeIAID_lt` proves that a symbol ID is below `2^len`, for every decoder state and offset.

**Code length.** `SBSYMCODELEN = ⌈log₂ SBNUMSYMS⌉` (and `SDSYMCODELEN` for refinement
aggregates). `JBIG2.Limits.maxSymbolsTotal` (default 2²⁰) makes it at most 20; the `UInt64`
`PREV` represents it exactly for `len ≤ 63`, which is the hypothesis 2.8 needs for fast = spec.
For `len ≥ 64` the result is still `< 2^len` (proved) but is not the spec value; a caller must
refuse such a length (`limitExceeded`) before allocating `2^len` contexts anyway.

## Shape, for the fast = spec proof (task 2.8)

The functions mirror `JBIG2.Spec.IntCode`: `nextPrev` = `Spec.IntCode.nextPrev` on `UInt32`
(`nextPrev_toNat`, proved here), `ranges` = `Spec.IntCode.ranges` with `UInt64` offsets
(`ranges_eq`), `selectRange` = `Spec.selectRange` followed (continuation style, so no tuple is
allocated) by `readBits` = `Spec.readBits` followed by `iaxResult`; `decodeIAx` = `iaxProc`;
`iaidLoop` = `Spec.iaidBits`, `decodeIAID` = `iaidProc`. Each fast MQ call
`d.decode (off + c)` corresponds to one `ask c` of the tree. Expected statement in 2.8:

* `SliceRel (cx : ByteArray) (off : Nat) (cxs : Spec.MQ.Contexts) : Prop :=
  off + cxs.length ≤ cx.size ∧ ∀ k < cxs.length, stateOf (ctxGet cx (off + k)) = cxs.get k`;
* from `Rel start d s G` (C2's relation for the whole array against a spec list `G`, e.g. the
  `stateOf` image of `d.cx`) and `SliceRel d.cx off cxs` with `cxs.length = 512`, the fast
  `decodeIAx d off` returns the spec `(decodeIAx s cxs).1`, `Sim` holds for the new states,
  `SliceRel` holds for the new contexts and every context outside `[off, off + 512)` is
  unchanged (`ctxGet_ctxSet`). Proof: induction along the tree, each step by
  `MQEquiv.decode_sim` plus "spec `decode` at `off + k` on `G` = spec `decode` at `k` on the
  slice" (`Contexts.get`/`put` commute with slicing for `k` below the length) and
  `iaxProc_asks` (the tree asks only `k < 512`; for `IAID`, `iaidProc_asks`: `k < 2^len`).
  The frame property gives the interleaved case.
-/

namespace JBIG2.IntDecode

open JBIG2.MQ

/-! ## Context layout -/

/-- The thirteen `IAx` integer procedures of T.88 (A.2): symbol dictionaries use `IADH`,
`IADW`, `IAEX`, `IAAI`; text regions `IADT`, `IAFS`, `IADS`, `IAIT`, `IARI`; refinement
deltas `IARDW`, `IARDH`, `IARDX`, `IARDY`. Each has its own 512 contexts. -/
inductive IAxKind where
  /-- `IADH`: height class delta height. -/
  | iadh
  /-- `IADW`: delta width. -/
  | iadw
  /-- `IAEX`: export flags. -/
  | iaex
  /-- `IAAI`: number of symbol instances in an aggregate. -/
  | iaai
  /-- `IADT`: strip delta T. -/
  | iadt
  /-- `IAFS`: first symbol instance S coordinate. -/
  | iafs
  /-- `IADS`: S coordinate delta. -/
  | iads
  /-- `IAIT`: T coordinate of an instance. -/
  | iait
  /-- `IARI`: refinement flag of an instance. -/
  | iari
  /-- `IARDW`: refinement delta width. -/
  | iardw
  /-- `IARDH`: refinement delta height. -/
  | iardh
  /-- `IARDX`: refinement X offset. -/
  | iardx
  /-- `IARDY`: refinement Y offset. -/
  | iardy
  deriving DecidableEq, Repr

/-- The position of an `IAx` kind in the layout, `0 … 12`. -/
def IAxKind.index : IAxKind → Nat
  | .iadh => 0 | .iadw => 1 | .iaex => 2 | .iaai => 3 | .iadt => 4 | .iafs => 5 | .iads => 6
  | .iait => 7 | .iari => 8 | .iardw => 9 | .iardh => 10 | .iardx => 11 | .iardy => 12

/-- Contexts of one `IAx` procedure. -/
def iaxContexts : Nat := 512

/-- Offset of the contexts of the `IAx` procedure `t` in the shared context array. -/
def IAxKind.offset (t : IAxKind) : Nat := t.index * iaxContexts

/-- Offset of the `IAID` contexts, after the thirteen `IAx` sets. -/
def iaidOffset : Nat := 13 * iaxContexts

/-- Size of the shared integer context array for `IAID` code length `len`. -/
def intContextsSize (len : Nat) : Nat := iaidOffset + 2 ^ len

/-- The shared integer context array, all contexts reset (E.3.7). -/
def freshIntContexts (len : Nat) : ByteArray := freshContexts (intContextsSize len)

/-- The `IAx` sets are disjoint and lie below the `IAID` set. -/
theorem IAxKind.offset_add_le (t : IAxKind) : t.offset + iaxContexts ≤ iaidOffset := by
  cases t <;> decide

/-- Distinct `IAx` kinds have disjoint context ranges. -/
theorem IAxKind.offset_disjoint (t u : IAxKind) (h : t ≠ u) :
    t.offset + iaxContexts ≤ u.offset ∨ u.offset + iaxContexts ≤ t.offset := by
  cases t <;> cases u <;> first | exact absurd rfl h | decide

/-! ## A.2: the `IAx` procedures -/

/-- A.2 step 3 on `UInt32`: if `PREV < 256` then `PREV = (PREV << 1) OR D`, otherwise
`PREV = (2·PREV + D) mod 256 + 256` (as `Spec.IntCode.nextPrev`). -/
@[inline] def nextPrev (p : UInt32) (d : Bool) : UInt32 :=
  let q := p * 2 + (if d then 1 else 0)
  if p < 256 then q else q % 256 + 256

/-- A.2 step 4: OOB (`none`) when `S = 1` and `V = 0`, else `V` or `−V`. -/
@[inline] def iaxResult (sign : Bool) (m : UInt64) : Option Int :=
  if sign then (if m == 0 then none else some (-(m.toNat : Int))) else some (m.toNat : Int)

/-- Read `n` value bits (most significant first) onto `acc`, each in context
`off + PREV mod 512`, then return the result `iaxResult sign (base + acc)` (as
`Spec.IntCode.readBits` followed by the leaf of `iaxProc`). -/
def readBits (off : Nat) (sign : Bool) (base : UInt64) :
    Nat → Dec → UInt32 → UInt64 → Option Int × Dec
  | 0, d, _, acc => (iaxResult sign (base + acc), d)
  | n + 1, d, prev, acc =>
    let (b, d) := d.decode (off + (prev % 512).toNat)
    readBits off sign base n d (nextPrev prev b) (acc * 2 + if b then 1 else 0)

/-- Table A.1 as `(number of value bits, offset)` (as `Spec.IntCode.ranges`). -/
def ranges : List (Nat × UInt64) :=
  [(2, 0), (4, 4), (6, 20), (8, 84), (12, 340), (32, 4436)]

/-- `ranges` is the spec table. -/
theorem ranges_eq : ranges.map (fun r => (r.1, r.2.toNat)) = JBIG2.Spec.IntCode.ranges := by
  decide

/-- The prefix of Figure A.1 (as `Spec.IntCode.selectRange`), continued by `readBits` of the
selected range. -/
def selectRange (off : Nat) (sign : Bool) :
    List (Nat × UInt64) → Dec → UInt32 → Option Int × Dec
  | [], d, _ => (iaxResult sign 0, d)
  | [(n, base)], d, prev => readBits off sign base n d prev 0
  | (n, base) :: r' :: rs, d, prev =>
    let (b, d) := d.decode (off + (prev % 512).toNat)
    if b then selectRange off sign (r' :: rs) d (nextPrev prev b)
    else readBits off sign base n d (nextPrev prev b) 0

/-- **Fast `IAx` decoder** (A.2) with its 512 contexts at `off, …, off + 511` of `d.cx`:
`PREV = 1`, the sign bit, the range prefix, the value bits. Returns the value (`none` = OOB)
and the decoder. -/
def decodeIAx (d : Dec) (off : Nat) : Option Int × Dec :=
  let (sign, d) := d.decode (off + 1)
  selectRange off sign ranges d (nextPrev 1 sign)

/-! ## A.3: the `IAID` procedure -/

/-- Read `n` bits with `PREV = (PREV << 1) OR D`, each in context `off + PREV` (as
`Spec.IntCode.iaidBits`); returns the final `PREV`. -/
def iaidLoop (off : Nat) : Nat → Dec → UInt64 → UInt64 × Dec
  | 0, d, prev => (prev, d)
  | n + 1, d, prev =>
    let (b, d) := d.decode (off + prev.toNat)
    iaidLoop off n d (prev * 2 + if b then 1 else 0)

/-- `2^len − 1` in `UInt64` (exact for `len < 64`). -/
@[inline] def idMask (len : Nat) : UInt64 := ((1 : UInt64) <<< len.toUInt64) - 1

/-- **Fast `IAID` decoder** (A.3) with code length `len` and its `2^len` contexts at
`off, …` of `d.cx`: `PREV = 1`, `len` bits, result `PREV − 2^len` (the low `len` bits of
`PREV`). Equal to the spec for `len ≤ 63` (see the module doc). -/
def decodeIAID (d : Dec) (off len : Nat) : Nat × Dec :=
  let (prev, d) := iaidLoop off len d 1
  ((prev &&& idMask len).toNat, d)

/-! ## Bounds -/

open JBIG2.Spec.IntCode (maxMagnitude) in
private theorem iaxResult_bound (sign : Bool) (m : UInt64) (hm : m.toNat ≤ maxMagnitude)
    (v : Int) (h : iaxResult sign m = some v) : -(maxMagnitude : Int) ≤ v ∧ v ≤ maxMagnitude := by
  unfold iaxResult at h
  split at h
  · split at h
    · exact absurd h (by simp)
    · simp only [Option.some.injEq] at h; subst h; omega
  · simp only [Option.some.injEq] at h; subst h; omega

private theorem maxMagnitude_lt : JBIG2.Spec.IntCode.maxMagnitude + 1 < 2 ^ 64 := by decide

open JBIG2.Spec.IntCode (maxMagnitude) in
private theorem readBits_bound (off : Nat) (sign : Bool) :
    ∀ (n : Nat) (base : UInt64) (d : Dec) (prev : UInt32) (acc : UInt64),
      base.toNat + (acc.toNat + 1) * 2 ^ n ≤ maxMagnitude + 1 →
      ∀ v, (readBits off sign base n d prev acc).1 = some v →
        -(maxMagnitude : Int) ≤ v ∧ v ≤ maxMagnitude
  | 0, base, d, prev, acc, hb, v, h => by
    simp only [readBits] at h
    refine iaxResult_bound sign _ ?_ v h
    have := maxMagnitude_lt
    rw [UInt64.toNat_add]
    simp only [Nat.pow_zero, Nat.mul_one] at hb
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  | n + 1, base, d, prev, acc, hb, v, h => by
    simp only [readBits] at h
    refine readBits_bound off sign n base _ _ _ ?_ v h
    have hml := maxMagnitude_lt
    have hp : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have e : (acc.toNat + 1) * 2 ^ (n + 1) = (acc.toNat * 2 + 2) * 2 ^ n := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ n) 2, ← Nat.mul_assoc, Nat.add_mul, Nat.one_mul]
    rw [e] at hb
    have h1 : (acc.toNat * 2 + 2) * 1 ≤ (acc.toNat * 2 + 2) * 2 ^ n := Nat.mul_le_mul_left _ hp
    generalize (d.decode (off + (prev % 512).toNat)).1 = b
    have hbit : (if b then (1 : UInt64) else 0).toNat ≤ 1 := by cases b <;> decide
    have hacc : (acc * 2 + if b then 1 else 0).toNat
        = acc.toNat * 2 + (if b then (1 : UInt64) else 0).toNat := by
      rw [UInt64.toNat_add, UInt64.toNat_mul]
      have : (2 : UInt64).toNat = 2 := rfl
      rw [this, Nat.mod_eq_of_lt (a := acc.toNat * 2) (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hacc]
    have : (acc.toNat * 2 + (if b then (1 : UInt64) else 0).toNat + 1) * 2 ^ n
        ≤ (acc.toNat * 2 + 2) * 2 ^ n := Nat.mul_le_mul_right _ (by omega)
    omega

open JBIG2.Spec.IntCode (maxMagnitude) in
private theorem selectRange_bound (off : Nat) (sign : Bool) :
    ∀ (l : List (Nat × UInt64)), (∀ r ∈ l, r.2.toNat + 2 ^ r.1 ≤ maxMagnitude + 1) →
      ∀ (d : Dec) (prev : UInt32) v, (selectRange off sign l d prev).1 = some v →
        -(maxMagnitude : Int) ≤ v ∧ v ≤ maxMagnitude
  | [], _, d, prev, v, h => by
    simp only [selectRange] at h
    exact iaxResult_bound sign 0 (by decide) v h
  | [(n, base)], hl, d, prev, v, h => by
    simp only [selectRange] at h
    have := hl (n, base) (by simp)
    exact readBits_bound off sign n base d prev 0 (by simpa using this) v h
  | (n, base) :: r' :: rs, hl, d, prev, v, h => by
    simp only [selectRange] at h
    generalize d.decode (off + (prev % 512).toNat) = p at h
    obtain ⟨b, d'⟩ := p
    cases b with
    | true =>
      exact selectRange_bound off sign (r' :: rs)
        (fun x hx => hl x (List.mem_cons_of_mem _ hx)) _ _ v h
    | false =>
      have := hl (n, base) (by simp)
      exact readBits_bound off sign n base _ _ 0 (by simpa using this) v h

/-- **Value bound of the fast `IAx` decoder.** For every decoder state and offset, a decoded
integer that is not OOB lies in `[−(4436 + 2³² − 1), 4436 + 2³² − 1]`. -/
theorem decodeIAx_bound (d : Dec) (off : Nat) (v : Int) (h : (decodeIAx d off).1 = some v) :
    -(JBIG2.Spec.IntCode.maxMagnitude : Int) ≤ v ∧ v ≤ JBIG2.Spec.IntCode.maxMagnitude := by
  unfold decodeIAx at h
  generalize d.decode (off + 1) = p at h
  obtain ⟨sign, d'⟩ := p
  exact selectRange_bound off sign ranges (by decide) d' _ v h

/-- The low `len` bits of a `UInt64` lie below `2^len`, for every `len`. -/
theorem and_idMask_lt (x : UInt64) (len : Nat) : (x &&& idMask len).toNat < 2 ^ len := by
  by_cases hl : len < 64
  · have hs : ((1 : UInt64) <<< len.toUInt64).toNat = 2 ^ len := by
      rw [UInt64.toNat_shiftLeft, UInt64.toNat_ofNat']
      have h1 : len % 2 ^ 64 = len := Nat.mod_eq_of_lt (by omega)
      have h2 : len % 64 = len := Nat.mod_eq_of_lt hl
      have h3 : (1 : UInt64).toNat = 1 := rfl
      rw [h1, h2, h3, Nat.shiftLeft_eq, Nat.one_mul]
      exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hl)
    have hm : (idMask len).toNat = 2 ^ len - 1 := by
      unfold idMask
      have hle : (1 : UInt64) ≤ (1 : UInt64) <<< len.toUInt64 := by
        rw [UInt64.le_iff_toNat_le, hs]; exact Nat.one_le_two_pow
      rw [UInt64.toNat_sub_of_le _ _ hle, hs]
      rfl
    rw [UInt64.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ Nat.one_le_two_pow
  · have h1 := UInt64.toNat_lt (x &&& idMask len)
    have h2 : 2 ^ 64 ≤ 2 ^ len := Nat.pow_le_pow_right (by decide) (by omega)
    omega

/-- **Value bound of the fast `IAID` decoder.** A decoded symbol ID of code length `len` is
below `2^len`, for every decoder state, offset and `len`. -/
theorem decodeIAID_lt (d : Dec) (off len : Nat) : (decodeIAID d off len).1 < 2 ^ len :=
  and_idMask_lt _ len

/-! ## Lemmas for the simulation of task 2.8 -/

/-- The fast `PREV` update keeps `PREV` below 512. -/
theorem nextPrev_lt (p : UInt32) (d : Bool) (h : p.toNat < 512) : (nextPrev p d).toNat < 512 := by
  have hb : (if d then (1 : UInt32) else 0).toNat ≤ 1 := by cases d <;> decide
  have hq : (p * 2 + if d then 1 else 0).toNat = p.toNat * 2 + (if d then (1 : UInt32) else 0).toNat := by
    rw [UInt32.toNat_add, UInt32.toNat_mul]
    have : (2 : UInt32).toNat = 2 := rfl
    rw [this, Nat.mod_eq_of_lt (a := p.toNat * 2) (by omega), Nat.mod_eq_of_lt (by omega)]
  unfold nextPrev
  simp only
  split
  · rename_i hp
    rw [UInt32.lt_iff_toNat_lt] at hp
    have : (256 : UInt32).toNat = 256 := rfl
    rw [hq]; omega
  · rw [UInt32.toNat_add, UInt32.toNat_mod, hq]
    have : (256 : UInt32).toNat = 256 := rfl
    rw [this]
    have := Nat.mod_lt (p.toNat * 2 + (if d then (1 : UInt32) else 0).toNat) (by decide : 256 > 0)
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- The fast `PREV` update is `Spec.IntCode.nextPrev` on the value, for `PREV < 512` (the
spec's `PREV` is always below 512). -/
theorem nextPrev_toNat (p : UInt32) (d : Bool) (h : p.toNat < 512) :
    (nextPrev p d).toNat = JBIG2.Spec.IntCode.nextPrev p.toNat d := by
  have hb : (if d then (1 : UInt32) else 0).toNat = d.toNat := by cases d <;> rfl
  have hq : (p * 2 + if d then 1 else 0).toNat = p.toNat * 2 + d.toNat := by
    rw [UInt32.toNat_add, UInt32.toNat_mul, hb]
    have h2 : (2 : UInt32).toNat = 2 := rfl
    have : d.toNat ≤ 1 := Bool.toNat_le d
    rw [h2, Nat.mod_eq_of_lt (a := p.toNat * 2) (by omega), Nat.mod_eq_of_lt (by omega)]
  have h256 : (256 : UInt32).toNat = 256 := rfl
  unfold nextPrev JBIG2.Spec.IntCode.nextPrev
  simp only [UInt32.lt_iff_toNat_lt, h256]
  split
  · exact hq
  · have hd : d.toNat ≤ 1 := Bool.toNat_le d
    rw [UInt32.toNat_add, UInt32.toNat_mod, hq, h256]
    have := Nat.mod_lt (p.toNat * 2 + d.toNat) (by decide : 256 > 0)
    exact Nat.mod_eq_of_lt (by omega)

/-! ## Batch decoders (tests; mirrors of `decodeIntsFresh` / `decodeIdsFresh`) -/

/-- Decode `k` integers in a row with the `IAx` set at `off`. -/
def decodeIntsAt (off : Nat) : Nat → Dec → List (Option Int)
  | 0, _ => []
  | k + 1, d =>
    let (v, d) := decodeIAx d off
    v :: decodeIntsAt off k d

/-- Decode `k` symbol IDs of code length `len` in a row with the `IAID` set at `off`. -/
def decodeIdsAt (off len : Nat) : Nat → Dec → List Nat
  | 0, _ => []
  | k + 1, d =>
    let (v, d) := decodeIAID d off len
    v :: decodeIdsAt off len k d

/-- Fast mirror of `Spec.IntCode.decodeIntsFresh`: `k` integers from fresh contexts. -/
def decodeIntsFresh (data : ByteArray) (k : Nat) : List (Option Int) :=
  decodeIntsAt 0 k (Dec.init data 0 data.size (freshContexts iaxContexts))

/-- Fast mirror of `Spec.IntCode.decodeIdsFresh`: `k` symbol IDs of code length `len` from
fresh contexts. -/
def decodeIdsFresh (data : ByteArray) (len k : Nat) : List Nat :=
  decodeIdsAt 0 len k (Dec.init data 0 data.size (freshContexts (2 ^ len)))

/-! ## Checks: fast = spec, encoder streams -/

/-- A list of bytes as a `ByteArray` (test data only). -/
private def bytesOf (l : List UInt8) : ByteArray := ⟨l.toArray⟩

/-- A linear congruential byte generator (test data only). -/
private def lcgBytes : Nat → Nat → List UInt8
  | 0, _ => []
  | n + 1, x =>
    let x := (x * 1103515245 + 12345) % 0x80000000
    UInt8.ofNat (x / 0x10000) :: lcgBytes n x

/-- Byte streams: random, `0xFF`-heavy (markers), short (the decoder runs past the end). -/
private def streams : List (List UInt8) :=
  ((List.range 24).map fun s => lcgBytes 64 (s + 1)) ++
  ((List.range 8).map fun s => (lcgBytes 64 (s + 100)).map fun b => if b < 0x60 then 0xFF else b) ++
  ((List.range 4).map fun s => lcgBytes 3 (s + 200)) ++ [[]]

/- `IAx`: fast = spec on every stream (OOB included wherever the spec produces it). -/
#guard streams.all fun data =>
  decodeIntsFresh (bytesOf data) 40 == JBIG2.Spec.IntCode.decodeIntsFresh data 40
/- The random streams do produce OOB and the 32-bit range. -/
#guard streams.any fun data => (JBIG2.Spec.IntCode.decodeIntsFresh data 40).contains none
#guard streams.any fun data => (decodeIntsFresh (bytesOf data) 40).any fun
  | some v => v.natAbs ≥ 4436 | none => false
/- `IAID` at code lengths 0 … 8: fast = spec. -/
#guard (List.range 9).all fun len => streams.all fun data =>
  decodeIdsFresh (bytesOf data) len 30 == JBIG2.Spec.IntCode.decodeIdsFresh data len 30

/-- Spec side of an interleaved run: tag `0`/`1` = an `IAx` procedure with its own list
(`IADT`/`IAFS` in the fast layout), tag `2` = `IAID` of length `len` with its own list. IDs
are returned as `some id`. -/
private def specInterleave (len : Nat) :
    List Nat → JBIG2.Spec.MQ.State → JBIG2.Spec.MQ.Contexts → JBIG2.Spec.MQ.Contexts →
      JBIG2.Spec.MQ.Contexts → List (Option Int)
  | [], _, _, _, _ => []
  | t :: ts, s, a, b, c =>
    if t = 0 then
      let (v, s, a) := JBIG2.Spec.IntCode.decodeIAx s a
      v :: specInterleave len ts s a b c
    else if t = 1 then
      let (v, s, b) := JBIG2.Spec.IntCode.decodeIAx s b
      v :: specInterleave len ts s a b c
    else
      let (v, s, c) := JBIG2.Spec.IntCode.decodeIAID len s c
      some (v : Int) :: specInterleave len ts s a b c

/-- Fast side of an interleaved run: one `Dec`, the layout offsets. -/
private def fastInterleave (len : Nat) : List Nat → Dec → List (Option Int)
  | [], _ => []
  | t :: ts, d =>
    if t = 0 then
      let (v, d) := decodeIAx d IAxKind.iadt.offset
      v :: fastInterleave len ts d
    else if t = 1 then
      let (v, d) := decodeIAx d IAxKind.iafs.offset
      v :: fastInterleave len ts d
    else
      let (v, d) := decodeIAID d iaidOffset len
      some (v : Int) :: fastInterleave len ts d

/-- A pseudo-random tag pattern over `{0, 1, 2}`. -/
private def pattern (seed k : Nat) : List Nat :=
  (List.range k).map fun i => (i * 7 + seed * 13 + i * i * seed) % 3

private def interleaveAgree (len : Nat) (data : List UInt8) (pat : List Nat) : Bool :=
  fastInterleave len pat (Dec.init (bytesOf data) 0 data.length (freshIntContexts len)) ==
    specInterleave len pat (JBIG2.Spec.MQ.initdec data) (JBIG2.Spec.MQ.freshContexts 512)
      (JBIG2.Spec.MQ.freshContexts 512) (JBIG2.Spec.MQ.freshContexts (2 ^ len))

/- Interleaving two `IAx` procedures and `IAID` on one stream: offsets = separate lists. -/
#guard (List.range 9).all fun len => (List.range 12).all fun i =>
  interleaveAgree len (streams.getD i []) (pattern i 40)

/-- Values in every range of Table A.1, both signs, boundaries and OOB. -/
private def testValues : List (Option Int) :=
  let ms : List Nat := [0, 1, 3, 4, 19, 20, 83, 84, 339, 340, 4435, 4436, 4437,
    4436 + 2 ^ 31, JBIG2.Spec.IntCode.maxMagnitude - 1, JBIG2.Spec.IntCode.maxMagnitude]
  (ms.map fun (m : Nat) => some (m : Int)) ++
  ((ms.filter (· ≠ 0)).map fun (m : Nat) => some (-(m : Int))) ++ [none, some 0, none, none]

/- Encoder streams (`JBIG2Encode/IntCode.lean`) decode back with the fast decoders. -/
#guard decodeIntsFresh (bytesOf (JBIG2.Encode.IntCode.encodeInts testValues))
  testValues.length = testValues
#guard testValues.all fun v =>
  decodeIntsFresh (bytesOf (JBIG2.Encode.IntCode.encodeInts [v])) 1 == [v]
#guard (List.range 9).all fun len =>
  let ids := if len ≤ 6 then List.range (2 ^ len) else
    (List.range 60).map (fun i => i * 2654435761 % 2 ^ len) ++ [0, 2 ^ len - 1]
  decodeIdsFresh (bytesOf (JBIG2.Encode.IntCode.encodeIds len ids)) len ids.length == ids

/-- Interleaved encoder stream: `(tag, value)` coded with the layout offsets in one context
space of `intContextsSize len`. -/
private def encodeInterleaved (len : Nat) (items : List (Nat × Option Int)) : List UInt8 :=
  JBIG2.Encode.MQ.encodeFresh (intContextsSize len) (items.flatMap fun (t, v) =>
    if t = 0 then (JBIG2.Encode.IntCode.encodeIAx v).map fun (c, b) => (IAxKind.iadt.offset + c, b)
    else if t = 1 then
      (JBIG2.Encode.IntCode.encodeIAx v).map fun (c, b) => (IAxKind.iafs.offset + c, b)
    else
      (JBIG2.Encode.IntCode.encodeIAID len ((v.getD 0).toNat)).map fun (c, b) =>
        (iaidOffset + c, b))

private def interleavedItems (len seed : Nat) : List (Nat × Option Int) :=
  (pattern seed testValues.length).zipIdx.map fun (t, i) =>
    if t = 2 then (2, some (((i * 37 + seed) % 2 ^ len : Nat) : Int))
    else (t, testValues.getD i none)

#guard (List.range 9).all fun len => (List.range 3).all fun seed =>
  let items := interleavedItems len seed
  let data := encodeInterleaved len items
  fastInterleave len (items.map (·.1)) (Dec.init (bytesOf data) 0 data.length (freshIntContexts len))
    == items.map (·.2)

/- jbig2dec-algorithm vectors (`JBIG2Encode/IntCode.lean`, decoded independently there). -/
#guard decodeIntsFresh (bytesOf [156, 2, 229, 47, 216, 137, 238, 154, 153, 161, 184, 123, 235,
    57, 255, 172]) 10 =
  [some 0, some (-1), some 7, none, some 100, some (-5000), some 2147488084, some (-339),
    some 3, some 4436]
#guard decodeIdsFresh (bytesOf [161, 72, 24, 153, 255, 172]) 5 6 = [0, 31, 17, 4, 4, 9]

/- `nextPrev` agrees with the spec on all 512 × 2 inputs. -/
#guard (List.range 512).all fun p => [false, true].all fun d =>
  (nextPrev p.toUInt32 d).toNat == JBIG2.Spec.IntCode.nextPrev p d

end JBIG2.IntDecode
