import JBIG2.Error

/-!
# Byte reader and MSB-first bit reader (Plan.md §3, §5.1, §5.2, §6; task 1.1)

The two low-level readers every parser and every Huffman/MMR decoder is built on.

* `Reader` — a big-endian byte reader over `data[pos, stop)` of a `ByteArray`. The end
  `stop` makes sub-ranges (`Reader.take`): a segment's data, a region's coded data. Every
  read is total and checked against `stop`; running past it returns `Error.truncated` with
  the reader's `stage` and, as offset, the absolute byte position of the failed read (so
  errors of sub-readers point into the whole input). Detail numbers: `a` = bytes requested,
  `b` = bytes left. Values are `Nat`, combined with `*` and `+`, so proofs stay in `omega`
  (jpeg2000-lean experience). T.88 stores every multi-byte field of the segment headers
  (7.2) and segment data headers (7.4) most significant byte first; signed 32-bit fields
  (e.g. region and strip coordinates) are two's complement (`Reader.i32`).
* `BitReader` — an MSB-first bit reader over the same kind of byte range, for Huffman coded
  data (T.88 Annex B) and MMR coded data (T.88 6.2.6, T.6): within each byte the most
  significant bit comes first. JBIG2 has no bit stuffing in these data. `readBit`,
  `readBits`, `peekBits`, `peekBitsPad` (zero-padded lookahead for table-driven decoding),
  `skipBits`, `alignToByte`, `bitPos`; `toReader` returns to byte reading after alignment.
  (The clause that states the bit order is to be re-checked against the T.88 text when it
  arrives, see `docs/standard.md`; every decoder of the survey reads MSB first.)
* Decoders generic over their bit source (Plan.md §5.1): the class `BitSource` with
  instances for `BitReader` and for `BitList` (a plain `List Bool` with a bit position), so
  a decoder written once is run on bytes in production and stated on bit lists in the
  specification. The link: `bitsOf : ByteArray → List Bool` (MSB first), the remaining bits
  `BitReader.remBits`, and `readBit_cons`/`readBits_ok`: reading `k` bits returns the first
  `k` of `remBits` and leaves the rest; `BitReader.Sim` relates a `BitReader` to the
  `BitList` with the same remaining bits, and every read preserves it with identical results
  and errors (`Sim.readBit`, `Sim.readBits`).

Proof support for the parse ∘ serialise round trips (task 1.7, the jpeg2000-lean
`MarkerRoundTrip` pattern): the predicate `Rd r l` ("`r` has exactly the bytes `l` left"),
`rd_ofByteArray`, and one lemma per primitive (`rd_u8`, `rd_u16`, `rd_u32`, `rd_i32`,
`rd_take`, `rd_skip`, `rd_atEnd`), each in a raw form (bytes in, value out) and a serialised
form over `be16`/`be32`/`beI32`.

Invariants are structural: `pos ≤ stop ≤ data.size` (`Reader`) and
`bpos ≤ 8 * stop`, `stop ≤ data.size` (`BitReader`); reads never change the buffer, the
end or the stage, and advance by exactly what they consume (the `*_spec` lemmas).
-/

namespace JBIG2

/-! ## Byte reader -/

/-- A big-endian byte reader over `data[pos, stop)`. Positions are absolute indices into
`data`, so sub-readers report offsets in the whole input. -/
structure Reader where
  /-- The underlying buffer (shared by sub-readers, never copied). -/
  data : ByteArray
  /-- The next byte to read. -/
  pos : Nat
  /-- One past the last readable byte. -/
  stop : Nat
  /-- The stage reported in errors. -/
  stage : Stage := .segment
  /-- The end lies within the buffer. -/
  stop_le : stop ≤ data.size
  /-- The position never exceeds the end. -/
  pos_le : pos ≤ stop

namespace Reader

/-- A reader over the whole buffer, from offset 0. -/
def ofByteArray (data : ByteArray) (stage : Stage := .segment) : Reader :=
  { data, pos := 0, stop := data.size, stage, stop_le := Nat.le_refl _,
    pos_le := Nat.zero_le _ }

/-- The same reader reporting errors with another stage. -/
def withStage (r : Reader) (stage : Stage) : Reader := { r with stage }

/-- Number of bytes left before the end. -/
def remaining (r : Reader) : Nat := r.stop - r.pos

/-- Whether no bytes are left. -/
def atEnd (r : Reader) : Bool := r.stop ≤ r.pos

/-- The `truncated` error for a read of `n` bytes at the current position: offset = position,
`a` = bytes requested, `b` = bytes left. -/
def truncErr (r : Reader) (n : Nat) : Error :=
  Error.truncated r.stage r.pos n r.remaining

/-- Reads one byte, as a `Nat` below 256. -/
@[inline] def u8 (r : Reader) : Except Error (Nat × Reader) :=
  if h : r.pos + 1 ≤ r.stop then
    .ok ((r.data.get r.pos (by have := r.stop_le; omega)).toNat,
      { r with pos := r.pos + 1, pos_le := h })
  else .error (r.truncErr 1)

/-- Reads a big-endian 16-bit unsigned value. -/
@[inline] def u16 (r : Reader) : Except Error (Nat × Reader) :=
  if h : r.pos + 2 ≤ r.stop then
    have hs := r.stop_le
    let b0 := (r.data.get r.pos (by omega)).toNat
    let b1 := (r.data.get (r.pos + 1) (by omega)).toNat
    .ok (b0 * 256 + b1, { r with pos := r.pos + 2, pos_le := h })
  else .error (r.truncErr 2)

/-- Reads a big-endian 32-bit unsigned value. -/
@[inline] def u32 (r : Reader) : Except Error (Nat × Reader) :=
  if h : r.pos + 4 ≤ r.stop then
    have hs := r.stop_le
    let b0 := (r.data.get r.pos (by omega)).toNat
    let b1 := (r.data.get (r.pos + 1) (by omega)).toNat
    let b2 := (r.data.get (r.pos + 2) (by omega)).toNat
    let b3 := (r.data.get (r.pos + 3) (by omega)).toNat
    .ok (((b0 * 256 + b1) * 256 + b2) * 256 + b3, { r with pos := r.pos + 4, pos_le := h })
  else .error (r.truncErr 4)

/-- The two's complement value of a 32-bit pattern `v < 2³²`. -/
def toSigned32 (v : Nat) : Int :=
  if v < 2147483648 then (v : Int) else (v : Int) - 4294967296

/-- Reads a big-endian two's complement signed 32-bit value, as an `Int` in
`[-2³¹, 2³¹)`. -/
@[inline] def i32 (r : Reader) : Except Error (Int × Reader) :=
  match r.u32 with
  | .ok (v, r') => .ok (toSigned32 v, r')
  | .error e => .error e

/-- Skips `n` bytes. -/
@[inline] def skip (r : Reader) (n : Nat) : Except Error Reader :=
  if h : r.pos + n ≤ r.stop then .ok { r with pos := r.pos + n, pos_le := h }
  else .error (r.truncErr n)

/-- Splits off the next `n` bytes as a sub-reader over `[pos, pos + n)` (same buffer, same
stage) and returns it with this reader advanced past them. -/
@[inline] def take (r : Reader) (n : Nat) : Except Error (Reader × Reader) :=
  if h : r.pos + n ≤ r.stop then
    let sub : Reader :=
      { data := r.data, pos := r.pos, stop := r.pos + n, stage := r.stage,
        stop_le := Nat.le_trans h r.stop_le, pos_le := Nat.le_add_right _ _ }
    .ok (sub, { r with pos := r.pos + n, pos_le := h })
  else .error (r.truncErr n)

/-- The sub-reader of the next `n` bytes, without advancing (`(take n).1`). -/
@[inline] def subReader (r : Reader) (n : Nat) : Except Error Reader :=
  match r.take n with
  | .ok (sub, _) => .ok sub
  | .error e => .error e

/-! ### Invariants and progress -/

/-- The position lies within the buffer. -/
theorem pos_le_size (r : Reader) : r.pos ≤ r.data.size := Nat.le_trans r.pos_le r.stop_le

/-- `atEnd` holds exactly when nothing remains. -/
theorem atEnd_iff (r : Reader) : r.atEnd = true ↔ r.remaining = 0 := by
  simp [atEnd, remaining]; omega

/-- `withStage` changes only the stage. -/
theorem withStage_spec (r : Reader) (s : Stage) :
    (r.withStage s).data = r.data ∧ (r.withStage s).pos = r.pos ∧
    (r.withStage s).stop = r.stop ∧ (r.withStage s).stage = s := ⟨rfl, rfl, rfl, rfl⟩

/-- A successful `u8` advances by exactly 1, keeps buffer, end and stage, and returns a value
below 256. -/
theorem u8_spec {r r' : Reader} {v : Nat} (h : r.u8 = .ok (v, r')) :
    r'.pos = r.pos + 1 ∧ r'.stop = r.stop ∧ r'.data = r.data ∧ r'.stage = r.stage ∧
    v < 256 := by
  unfold u8 at h; split at h
  · cases h; exact ⟨rfl, rfl, rfl, rfl, UInt8.toNat_lt _⟩
  · cases h

/-- A successful `u16` advances by exactly 2, keeps buffer, end and stage, and returns a
value below 2¹⁶. -/
theorem u16_spec {r r' : Reader} {v : Nat} (h : r.u16 = .ok (v, r')) :
    r'.pos = r.pos + 2 ∧ r'.stop = r.stop ∧ r'.data = r.data ∧ r'.stage = r.stage ∧
    v < 65536 := by
  unfold u16 at h; split at h
  · cases h
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    have := UInt8.toNat_lt (r.data.get r.pos (by have := r.stop_le; omega))
    have := UInt8.toNat_lt (r.data.get (r.pos + 1) (by have := r.stop_le; omega))
    omega
  · cases h

/-- A successful `u32` advances by exactly 4, keeps buffer, end and stage, and returns a
value below 2³². -/
theorem u32_spec {r r' : Reader} {v : Nat} (h : r.u32 = .ok (v, r')) :
    r'.pos = r.pos + 4 ∧ r'.stop = r.stop ∧ r'.data = r.data ∧ r'.stage = r.stage ∧
    v < 4294967296 := by
  unfold u32 at h; split at h
  · cases h
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    have := UInt8.toNat_lt (r.data.get r.pos (by have := r.stop_le; omega))
    have := UInt8.toNat_lt (r.data.get (r.pos + 1) (by have := r.stop_le; omega))
    have := UInt8.toNat_lt (r.data.get (r.pos + 2) (by have := r.stop_le; omega))
    have := UInt8.toNat_lt (r.data.get (r.pos + 3) (by have := r.stop_le; omega))
    omega
  · cases h

/-- `toSigned32` maps `[0, 2³²)` onto `[-2³¹, 2³¹)`. -/
theorem toSigned32_range {v : Nat} (_h : v < 4294967296) :
    -2147483648 ≤ toSigned32 v ∧ toSigned32 v < 2147483648 := by
  unfold toSigned32; split <;> omega

/-- A successful `i32` advances by exactly 4, keeps buffer, end and stage, and returns a
value in `[-2³¹, 2³¹)`. -/
theorem i32_spec {r r' : Reader} {v : Int} (h : r.i32 = .ok (v, r')) :
    r'.pos = r.pos + 4 ∧ r'.stop = r.stop ∧ r'.data = r.data ∧ r'.stage = r.stage ∧
    -2147483648 ≤ v ∧ v < 2147483648 := by
  unfold i32 at h
  split at h
  · rename_i u r1 hu
    cases h
    obtain ⟨a, b, c, d, e⟩ := u32_spec hu
    exact ⟨a, b, c, d, toSigned32_range e⟩
  · cases h

/-- A successful `skip n` advances by exactly `n` and keeps buffer, end and stage. -/
theorem skip_spec {r r' : Reader} {n : Nat} (h : r.skip n = .ok r') :
    r'.pos = r.pos + n ∧ r'.stop = r.stop ∧ r'.data = r.data ∧ r'.stage = r.stage := by
  unfold skip at h; split at h
  · cases h; exact ⟨rfl, rfl, rfl, rfl⟩
  · cases h

/-- A successful `take n` yields a sub-reader over exactly `[pos, pos + n)` of the same
buffer, within the parent's range, and advances the parent by exactly `n`. -/
theorem take_spec {r sub r' : Reader} {n : Nat} (h : r.take n = .ok (sub, r')) :
    sub.pos = r.pos ∧ sub.stop = r.pos + n ∧ sub.data = r.data ∧ sub.stage = r.stage ∧
    sub.stop ≤ r.stop ∧
    r'.pos = r.pos + n ∧ r'.stop = r.stop ∧ r'.data = r.data ∧ r'.stage = r.stage := by
  unfold take at h; split at h
  · rename_i hle; cases h; exact ⟨rfl, rfl, rfl, rfl, hle, rfl, rfl, rfl, rfl⟩
  · cases h

/-- `subReader n` is the first component of `take n`. -/
theorem subReader_spec {r sub : Reader} {n : Nat} (h : r.subReader n = .ok sub) :
    sub.pos = r.pos ∧ sub.stop = r.pos + n ∧ sub.data = r.data ∧ sub.stage = r.stage ∧
    sub.stop ≤ r.stop := by
  unfold subReader at h
  split at h
  · rename_i s r' ht; cases h
    obtain ⟨a, b, c, d, e, -⟩ := take_spec ht
    exact ⟨a, b, c, d, e⟩
  · cases h

/-! ### Errors: a read fails exactly when too few bytes remain -/

/-- `u8` fails exactly when no byte is left, with `truncated` at the current position. -/
theorem u8_error_iff (r : Reader) :
    r.u8 = .error (r.truncErr 1) ↔ r.remaining < 1 := by
  unfold u8 remaining; split <;> simp <;> omega

/-- `u16` fails exactly when fewer than 2 bytes are left, with `truncated` at the current
position. -/
theorem u16_error_iff (r : Reader) :
    r.u16 = .error (r.truncErr 2) ↔ r.remaining < 2 := by
  unfold u16 remaining; split <;> simp <;> omega

/-- `u32` fails exactly when fewer than 4 bytes are left, with `truncated` at the current
position. -/
theorem u32_error_iff (r : Reader) :
    r.u32 = .error (r.truncErr 4) ↔ r.remaining < 4 := by
  unfold u32 remaining; split <;> simp <;> omega

/-- `skip n` fails exactly when fewer than `n` bytes are left, with `truncated` at the
current position. -/
theorem skip_error_iff (r : Reader) (n : Nat) :
    r.skip n = .error (r.truncErr n) ↔ r.remaining < n := by
  have := r.pos_le
  unfold skip remaining; split <;> simp <;> omega

/-- `take n` fails exactly when fewer than `n` bytes are left, with `truncated` at the
current position. -/
theorem take_error_iff (r : Reader) (n : Nat) :
    r.take n = .error (r.truncErr n) ↔ r.remaining < n := by
  have := r.pos_le
  unfold take remaining; split <;> simp <;> omega

/-- Every error of `u8`, `u16`, `u32` is the `truncated` error at the current position. -/
theorem u32_error {r : Reader} {e : Error} (h : r.u32 = .error e) :
    e = r.truncErr 4 ∧ r.remaining < 4 := by
  unfold u32 at h; split at h
  · cases h
  · cases h; exact ⟨rfl, by unfold remaining; omega⟩

end Reader

/-! ## Byte lists held by a reader (round-trip proof support) -/

/-- A byte list as a `ByteArray`. -/
def pack (l : List UInt8) : ByteArray := ⟨l.toArray⟩

/-- `Rd r l`: the reader `r` has exactly the bytes `l` left (`data[pos, stop)` is `l`). -/
def Rd (r : Reader) (l : List UInt8) : Prop :=
  r.stop = r.pos + l.length ∧ ∀ i (h : i < l.length), r.data.data[r.pos + i]? = some l[i]

/-- Big-endian serialisation of a 16-bit value (taken modulo 2¹⁶). -/
def be16 (v : Nat) : List UInt8 := [UInt8.ofNat (v / 256), UInt8.ofNat v]

/-- Big-endian serialisation of a 32-bit value (taken modulo 2³²). -/
def be32 (v : Nat) : List UInt8 :=
  [UInt8.ofNat (v / 16777216), UInt8.ofNat (v / 65536), UInt8.ofNat (v / 256), UInt8.ofNat v]

/-- The 32-bit two's complement pattern of an `Int` in `[-2³¹, 2³¹)`. -/
def fromSigned32 (i : Int) : Nat := if 0 ≤ i then i.toNat else (i + 4294967296).toNat

/-- Big-endian two's complement serialisation of a signed 32-bit value. -/
def beI32 (i : Int) : List UInt8 := be32 (fromSigned32 i)

/-- A reader over a packed byte list has exactly that list left. -/
theorem rd_ofByteArray (l : List UInt8) (st : Stage) :
    Rd (Reader.ofByteArray (pack l) st) l := by
  refine ⟨?_, ?_⟩
  · simp [Reader.ofByteArray, pack, ByteArray.size]
  · intro i h; simp [Reader.ofByteArray, pack, h]

/-- `Rd` does not depend on the stage. -/
theorem rd_withStage {r : Reader} {l : List UInt8} (h : Rd r l) (s : Stage) :
    Rd (r.withStage s) l := h

/-- Under `Rd r l`, the byte at `r.pos + k` is `l[k]`. -/
theorem rd_get {r : Reader} {l : List UInt8} (h : Rd r l) (k : Nat) (hk' : k < l.length) (hk) :
    r.data.get (r.pos + k) hk = l[k] := by
  have := h.2 k hk'
  rw [Array.getElem?_eq_some_iff] at this
  obtain ⟨_, h3⟩ := this
  simpa [ByteArray.get] using h3

/-- Under `Rd r l`, `r.remaining` is the length of `l`. -/
theorem rd_remaining {r : Reader} {l : List UInt8} (h : Rd r l) : r.remaining = l.length := by
  simp [Reader.remaining, h.1]

/-- Under `Rd r l`, the reader is at its end exactly when `l` is empty. -/
theorem rd_atEnd {r : Reader} {l : List UInt8} (h : Rd r l) : r.atEnd = l.isEmpty := by
  have := h.1
  cases l <;> simp [Reader.atEnd, this]

/-- Advancing a reader by `n` bytes leaves `l.drop n`. -/
theorem rd_adv {r : Reader} {l : List UInt8} (h : Rd r l) (n : Nat) (hn : r.pos + n ≤ r.stop) :
    Rd { r with pos := r.pos + n, pos_le := hn } (l.drop n) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · simp; omega
  · intro i hi
    have := h2 (n + i) (by simp at hi; omega)
    simpa [Nat.add_assoc] using this

/-- `u8` reads back the first byte. -/
theorem rd_u8 {r : Reader} {b : UInt8} {l : List UInt8} (h : Rd r (b :: l)) :
    ∃ r', r.u8 = .ok (b.toNat, r') ∧ Rd r' l := by
  unfold Reader.u8; split
  · rename_i hn
    refine ⟨_, ?_, rd_adv h 1 hn⟩
    have := rd_get h 0 (by simp) (by have := r.stop_le; omega)
    simp only [Nat.add_zero] at this
    simp [this]
  · have := h.1; simp at this; omega

/-- `u16` reads two bytes `hi, lo` as `hi * 256 + lo`. -/
theorem rd_u16' {r : Reader} {b0 b1 : UInt8} {l : List UInt8} (h : Rd r (b0 :: b1 :: l)) :
    ∃ r', r.u16 = .ok (b0.toNat * 256 + b1.toNat, r') ∧ Rd r' l := by
  unfold Reader.u16; split
  · rename_i hn
    refine ⟨_, ?_, by simpa using rd_adv h 2 hn⟩
    have g0 := rd_get h 0 (by simp) (by have := r.stop_le; omega)
    have g1 := rd_get h 1 (by simp) (by have := r.stop_le; omega)
    simp only [Nat.add_zero] at g0
    simp [g0, g1]
  · have := h.1; simp at this; omega

/-- `u32` reads four bytes `b0, b1, b2, b3` as `((b0 * 256 + b1) * 256 + b2) * 256 + b3`. -/
theorem rd_u32' {r : Reader} {b0 b1 b2 b3 : UInt8} {l : List UInt8}
    (h : Rd r (b0 :: b1 :: b2 :: b3 :: l)) :
    ∃ r', r.u32 = .ok (((b0.toNat * 256 + b1.toNat) * 256 + b2.toNat) * 256 + b3.toNat, r') ∧
      Rd r' l := by
  unfold Reader.u32; split
  · rename_i hn
    refine ⟨_, ?_, by simpa using rd_adv h 4 hn⟩
    have g0 := rd_get h 0 (by simp) (by have := r.stop_le; omega)
    have g1 := rd_get h 1 (by simp) (by have := r.stop_le; omega)
    have g2 := rd_get h 2 (by simp) (by have := r.stop_le; omega)
    have g3 := rd_get h 3 (by simp) (by have := r.stop_le; omega)
    simp only [Nat.add_zero] at g0
    simp [g0, g1, g2, g3]
  · have := h.1; simp at this; omega

/-- `u16` reads back `be16 v` as `v`, for `v < 2¹⁶`. -/
theorem rd_u16 {r : Reader} {v : Nat} {l : List UInt8} (hv : v < 65536)
    (h : Rd r (be16 v ++ l)) : ∃ r', r.u16 = .ok (v, r') ∧ Rd r' l := by
  obtain ⟨r', h1, h2⟩ := rd_u16' (by simpa [be16] using h)
  refine ⟨r', ?_, h2⟩
  rw [h1]
  simp only [UInt8.toNat_ofNat']
  congr 2
  omega

/-- `u32` reads back `be32 v` as `v`, for `v < 2³²`. -/
theorem rd_u32 {r : Reader} {v : Nat} {l : List UInt8} (hv : v < 4294967296)
    (h : Rd r (be32 v ++ l)) : ∃ r', r.u32 = .ok (v, r') ∧ Rd r' l := by
  obtain ⟨r', h1, h2⟩ := rd_u32' (by simpa [be32] using h)
  refine ⟨r', ?_, h2⟩
  rw [h1]
  simp only [UInt8.toNat_ofNat']
  congr 2
  omega

/-- `toSigned32` inverts `fromSigned32` on `[-2³¹, 2³¹)`. -/
theorem toSigned32_fromSigned32 {i : Int} (h1 : -2147483648 ≤ i) (h2 : i < 2147483648) :
    Reader.toSigned32 (fromSigned32 i) = i ∧ fromSigned32 i < 4294967296 := by
  unfold Reader.toSigned32 fromSigned32
  by_cases h : 0 ≤ i
  · simp only [h, ↓reduceIte]
    split <;> omega
  · simp only [h, ↓reduceIte]
    split <;> omega

/-- `i32` reads back `beI32 i` as `i`, for `i` in `[-2³¹, 2³¹)`. -/
theorem rd_i32 {r : Reader} {i : Int} {l : List UInt8} (h1 : -2147483648 ≤ i)
    (h2 : i < 2147483648) (h : Rd r (beI32 i ++ l)) :
    ∃ r', r.i32 = .ok (i, r') ∧ Rd r' l := by
  obtain ⟨e, hlt⟩ := toSigned32_fromSigned32 h1 h2
  obtain ⟨r', hu, hr⟩ := rd_u32 hlt h
  exact ⟨r', by simp [Reader.i32, hu, e], hr⟩

/-- `skip n` drops exactly the first `n` held bytes. -/
theorem rd_skip {r : Reader} {a l : List UInt8} (h : Rd r (a ++ l)) :
    ∃ r', r.skip a.length = .ok r' ∧ Rd r' l := by
  unfold Reader.skip; split
  · rename_i hn
    exact ⟨_, rfl, by simpa using rd_adv h a.length hn⟩
  · have := h.1; simp at this; omega

/-- `take n` splits the held bytes `a ++ l` (with `a.length = n`) into a sub-reader holding
exactly `a` and the advanced reader holding `l`. -/
theorem rd_take {r : Reader} {a l : List UInt8} (h : Rd r (a ++ l)) :
    ∃ sub r', r.take a.length = .ok (sub, r') ∧ Rd sub a ∧ Rd r' l := by
  unfold Reader.take; split
  · rename_i hn
    refine ⟨_, _, rfl, ⟨rfl, ?_⟩, by simpa using rd_adv h a.length hn⟩
    intro i hi
    have := h.2 i (by simp; omega)
    simpa [List.getElem_append_left hi] using this
  · have := h.1; simp at this; omega

/-! ## Bits of bytes, MSB first -/

/-- Bit `j` (0 = least significant) of a byte. -/
@[inline] def bitOf (x : UInt8) (j : Nat) : Bool := (x >>> j.toUInt8) &&& 1 != 0

/-- The eight bits of a byte, most significant first. -/
def byteBits (x : UInt8) : List Bool :=
  [bitOf x 7, bitOf x 6, bitOf x 5, bitOf x 4, bitOf x 3, bitOf x 2, bitOf x 1, bitOf x 0]

/-- The bits of a byte list, each byte most significant bit first. -/
def bitsOfList (l : List UInt8) : List Bool := l.flatMap byteBits

/-- The bits of a byte array, each byte most significant bit first (T.88 Huffman and MMR
data). -/
def bitsOf (d : ByteArray) : List Bool := bitsOfList d.data.toList

/-- The number a bit list denotes, first bit most significant, appended to `acc`. -/
def bitsToNat (acc : Nat) (l : List Bool) : Nat :=
  l.foldl (fun a b => 2 * a + (if b then 1 else 0)) acc

/-- `bitOf` in arithmetic form: bit `j < 8` of `x` is `x / 2^j % 2`. -/
theorem bitOf_eq (x : UInt8) (j : Nat) (hj : j < 8) : bitOf x j = (x.toNat / 2 ^ j % 2 == 1) := by
  have key : ∀ x : UInt8, ∀ j : Fin 8, bitOf x j.val = (x.toNat / 2 ^ j.val % 2 == 1) := by
    decide +kernel
  exact key x ⟨j, hj⟩

/-- The 8 bits of a byte. -/
theorem length_byteBits (x : UInt8) : (byteBits x).length = 8 := rfl

/-- Bit `j` of `byteBits x` is bit `7 - j` of `x`. -/
theorem getElem_byteBits (x : UInt8) (j : Nat) (h : j < (byteBits x).length) :
    (byteBits x)[j] = bitOf x (7 - j) := by
  simp only [length_byteBits] at h
  match j, h with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl

/-- Eight bits per byte. -/
theorem length_bitsOfList (l : List UInt8) : (bitsOfList l).length = 8 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [bitsOfList, List.flatMap_cons, List.length_append, length_byteBits] at ih ⊢
    rw [ih, List.length_cons]; omega

/-- Bit `i` of `bitsOfList l` is bit `7 - i % 8` of byte `i / 8`. -/
theorem getElem_bitsOfList (l : List UInt8) (i : Nat) (h : i < (bitsOfList l).length) :
    (bitsOfList l)[i] =
      bitOf (l[i / 8]'(by rw [length_bitsOfList] at h; omega)) (7 - i % 8) := by
  induction l generalizing i with
  | nil => simp [length_bitsOfList] at h
  | cons a l ih =>
    have hl := length_bitsOfList l
    have e : bitsOfList (a :: l) = byteBits a ++ bitsOfList l := by
      simp [bitsOfList, List.flatMap_cons]
    simp only [e]
    by_cases hi : i < 8
    · rw [List.getElem_append_left (by rw [length_byteBits]; exact hi), getElem_byteBits]
      have h8 : i / 8 = 0 := by omega
      have h8' : i % 8 = i := by omega
      simp only [h8, h8', List.getElem_cons_zero]
    · rw [List.getElem_append_right (by rw [length_byteBits]; omega)]
      have hi' : i - (byteBits a).length < (bitsOfList l).length := by
        rw [length_byteBits]; rw [length_bitsOfList, List.length_cons] at h; omega
      rw [ih _ hi']
      simp only [length_byteBits]
      have h8 : i / 8 = (i - 8) / 8 + 1 := by omega
      have h8' : (i - 8) % 8 = i % 8 := by omega
      simp only [h8', List.getElem_cons, h8]
      rfl

/-- The bits of a byte array: `8 * size` of them. -/
theorem length_bitsOf (d : ByteArray) : (bitsOf d).length = 8 * d.size := by
  rw [bitsOf, length_bitsOfList, Array.length_toList]; rfl

/-- Bit `i` of `bitsOf d` is bit `7 - i % 8` of byte `i / 8`. -/
theorem getElem_bitsOf (d : ByteArray) (i : Nat) (h : i < (bitsOf d).length) :
    (bitsOf d)[i] = bitOf (d.get (i / 8) (by rw [length_bitsOf] at h; omega)) (7 - i % 8) := by
  simp only [bitsOf]
  rw [getElem_bitsOfList]
  simp [ByteArray.get]

/-- `bitsOfList` of a concatenation. -/
theorem bitsOfList_append (a b : List UInt8) :
    bitsOfList (a ++ b) = bitsOfList a ++ bitsOfList b := by
  simp [bitsOfList, List.flatMap_append]

/-- `bitsToNat` of a concatenation. -/
theorem bitsToNat_append (acc : Nat) (a b : List Bool) :
    bitsToNat acc (a ++ b) = bitsToNat (bitsToNat acc a) b := by
  simp [bitsToNat, List.foldl_append]

/-! ## Abstract bit sources (Plan.md §5.1: decoders generic over their bit source) -/

/-- A source of bits read one at a time, most significant first. Decoders for Huffman and
MMR data are written against this class, so they run on a `BitReader` in production and on
a `BitList` in the specification. -/
class BitSource (σ : Type) where
  /-- Reads the next bit; fails with `truncated` when none is left. -/
  readBit : σ → Except Error (Bool × σ)

namespace BitSource

/-- Reads `k` bits through any bit source, appending them to `acc` (first bit most
significant; structural recursion on `k`). -/
def readBitsAux {σ : Type} [BitSource σ] (s : σ) (acc : Nat) : Nat → Except Error (Nat × σ)
  | 0 => .ok (acc, s)
  | k + 1 =>
    match readBit s with
    | .ok (b, s') => readBitsAux s' (2 * acc + (if b then 1 else 0)) k
    | .error e => .error e

/-- Reads `k` bits as an unsigned number, first bit most significant. -/
def readBits {σ : Type} [BitSource σ] (s : σ) (k : Nat) : Except Error (Nat × σ) :=
  readBitsAux s 0 k

end BitSource

/-- A bit list with a bit position: the specification's bit source. `bits` are the bits not
yet read; `bpos` counts the bits already read from the start of the data, so errors report
the same byte offset (`bpos / 8`) as a `BitReader` over the same data. -/
structure BitList where
  /-- The bits not yet read. -/
  bits : List Bool
  /-- Bits read so far, counted from the start of the underlying data. -/
  bpos : Nat := 0
  /-- The stage reported in errors. -/
  stage : Stage := .huffman

namespace BitList

/-- Reads the first bit; `truncated` at byte offset `bpos / 8` when the list is empty. -/
def readBit (s : BitList) : Except Error (Bool × BitList) :=
  match s.bits with
  | [] => .error (Error.truncated s.stage (s.bpos / 8))
  | b :: rest => .ok (b, { s with bits := rest, bpos := s.bpos + 1 })

/-- A bit list is a bit source. -/
instance : BitSource BitList := ⟨readBit⟩

/-- Reading `k ≤ length` bits from a `BitList` returns the number the first `k` bits denote
and leaves the rest. -/
theorem readBitsAux_ok (s : BitList) (acc k : Nat) (hk : k ≤ s.bits.length) :
    BitSource.readBitsAux s acc k =
      .ok (bitsToNat acc (s.bits.take k),
        { s with bits := s.bits.drop k, bpos := s.bpos + k }) := by
  induction k generalizing s acc with
  | zero => simp [BitSource.readBitsAux, bitsToNat]
  | succ k ih =>
    obtain ⟨bits, bpos, st⟩ := s
    cases bits with
    | nil => simp at hk
    | cons b rest =>
      simp only [BitSource.readBitsAux, BitSource.readBit, readBit]
      simp only [List.length_cons] at hk
      rw [ih _ _ (by simpa using hk)]
      simp [bitsToNat, Nat.add_assoc, Nat.add_comm 1 k]

end BitList

/-! ## Byte-backed MSB-first bit reader -/

/-- An MSB-first bit reader over bytes `data[·, stop)`. `bpos` is the absolute bit position
of the next bit: byte `bpos / 8`, bit `7 - bpos % 8` of that byte. -/
structure BitReader where
  /-- The underlying buffer. -/
  data : ByteArray
  /-- Absolute bit position of the next bit (8 × byte index + bit within the byte). -/
  bpos : Nat
  /-- One past the last readable byte. -/
  stop : Nat
  /-- The stage reported in errors. -/
  stage : Stage := .huffman
  /-- The end lies within the buffer. -/
  stop_le : stop ≤ data.size
  /-- The bit position never exceeds the end. -/
  bpos_le : bpos ≤ 8 * stop

namespace BitReader

/-- Starts a bit reader at a byte reader's position, over the same range. -/
def ofReader (r : Reader) (stage : Stage := .huffman) : BitReader :=
  { data := r.data, bpos := 8 * r.pos, stop := r.stop, stage, stop_le := r.stop_le,
    bpos_le := by have := r.pos_le; omega }

/-- A bit reader over a whole buffer. -/
def ofByteArray (data : ByteArray) (stage : Stage := .huffman) : BitReader :=
  ofReader (Reader.ofByteArray data) stage

/-- The bit position (absolute, in bits). -/
def bitPos (b : BitReader) : Nat := b.bpos

/-- The byte position of the next whole byte: `⌈bpos / 8⌉`. -/
def bytePos (b : BitReader) : Nat := (b.bpos + 7) / 8

/-- Number of bits left before the end. -/
def bitsLeft (b : BitReader) : Nat := 8 * b.stop - b.bpos

/-- Whether the position is on a byte boundary. -/
def aligned (b : BitReader) : Bool := b.bpos % 8 == 0

/-- The bits not yet read: `bitsOf data` from `bpos` to `8 * stop`. -/
def remBits (b : BitReader) : List Bool :=
  ((bitsOf b.data).drop b.bpos).take (8 * b.stop - b.bpos)

/-- The bit source view of this reader: its remaining bits, position and stage. -/
def toBitList (b : BitReader) : BitList := { bits := b.remBits, bpos := b.bpos, stage := b.stage }

/-- Reads one bit, MSB first; `truncated` at byte offset `bpos / 8` past the end. -/
@[inline] def readBit (b : BitReader) : Except Error (Bool × BitReader) :=
  if h : b.bpos < 8 * b.stop then
    let byte := b.data.get (b.bpos / 8) (by have := b.stop_le; omega)
    .ok (bitOf byte (7 - b.bpos % 8), { b with bpos := b.bpos + 1, bpos_le := h })
  else .error (Error.truncated b.stage (b.bpos / 8))

/-- A byte-backed bit reader is a bit source. -/
instance : BitSource BitReader := ⟨readBit⟩

/-- Reads `k` bits as an unsigned number, first bit most significant (any `k`; the result is
below `2^k`). On truncation, the error is the one of the first bit that could not be read. -/
def readBits (b : BitReader) (k : Nat) : Except Error (Nat × BitReader) :=
  BitSource.readBits b k

/-- The next `k` bits as a number, without consuming them. -/
def peekBits (b : BitReader) (k : Nat) : Except Error Nat :=
  match b.readBits k with
  | .ok (v, _) => .ok v
  | .error e => .error e

/-- Bit `i` (absolute bit position) of the range, 0 past the end. -/
@[inline] def bitAtPad (b : BitReader) (i : Nat) : Bool :=
  if h : i < 8 * b.stop then bitOf (b.data.get (i / 8) (by have := b.stop_le; omega)) (7 - i % 8)
  else false

/-- `peekBitsPadAux b i acc k`: `k` bits from absolute position `i`, zero past the end. -/
def peekBitsPadAux (b : BitReader) (i acc : Nat) : Nat → Nat
  | 0 => acc
  | k + 1 => peekBitsPadAux b (i + 1) (2 * acc + (if b.bitAtPad i then 1 else 0)) k

/-- The next `k` bits as a number, zero-padded past the end, without consuming them (total;
for table-driven Huffman decoding near the end of the data). -/
def peekBitsPad (b : BitReader) (k : Nat) : Nat := peekBitsPadAux b b.bpos 0 k

/-- Skips `n` bits; `truncated` (at byte offset `bpos / 8`, `a` = `n`, `b` = bits left) if
fewer remain. -/
@[inline] def skipBits (b : BitReader) (n : Nat) : Except Error BitReader :=
  if h : b.bpos + n ≤ 8 * b.stop then .ok { b with bpos := b.bpos + n, bpos_le := h }
  else .error (Error.truncated b.stage (b.bpos / 8) n b.bitsLeft)

/-- Moves to the next byte boundary (no-op when aligned); total. T.88 6.2.6: MMR data end
byte-aligned. -/
@[inline] def alignToByte (b : BitReader) : BitReader :=
  { b with bpos := (b.bpos + 7) / 8 * 8, bpos_le := by have := b.bpos_le; omega }

/-- A byte reader at the next whole byte (`bytePos`), over the same range. -/
def toReader (b : BitReader) (stage : Stage := .segment) : Reader :=
  { data := b.data, pos := (b.bpos + 7) / 8, stop := b.stop, stage, stop_le := b.stop_le,
    pos_le := by have := b.bpos_le; omega }

/-! ### Bit reader lemmas -/

/-- The number of remaining bits is `bitsLeft`. -/
theorem length_remBits (b : BitReader) : b.remBits.length = b.bitsLeft := by
  have := b.stop_le; have := b.bpos_le
  simp [remBits, bitsLeft, length_bitsOf]; omega

/-- Reading one bit: if bits remain, the next one is the head of `remBits` and the new
reader holds the tail, one bit further, with the same buffer, end and stage. -/
theorem readBit_cons {b : BitReader} {x : Bool} {rest : List Bool} (h : b.remBits = x :: rest) :
    ∃ b', b.readBit = .ok (x, b') ∧ b'.remBits = rest ∧ b'.bpos = b.bpos + 1 ∧
      b'.data = b.data ∧ b'.stop = b.stop ∧ b'.stage = b.stage := by
  have hs := b.stop_le
  have hlt : b.bpos < 8 * b.stop := by
    have := length_remBits b; rw [h] at this; simp [bitsLeft] at this; omega
  have hlen : b.bpos < (bitsOf b.data).length := by rw [length_bitsOf]; omega
  have hd : (bitsOf b.data).drop b.bpos =
      (bitsOf b.data)[b.bpos] :: (bitsOf b.data).drop (b.bpos + 1) :=
    List.drop_eq_getElem_cons hlen
  have hm : 8 * b.stop - b.bpos = (8 * b.stop - (b.bpos + 1)) + 1 := by omega
  have hr : b.remBits = (bitsOf b.data)[b.bpos] ::
      ((bitsOf b.data).drop (b.bpos + 1)).take (8 * b.stop - (b.bpos + 1)) := by
    simp only [remBits]; rw [hd, hm, List.take_succ_cons]
  rw [hr] at h
  simp only [List.cons.injEq] at h
  obtain ⟨hx, hrest⟩ := h
  refine ⟨{ b with bpos := b.bpos + 1, bpos_le := hlt }, ?_, hrest, rfl, rfl, rfl, rfl⟩
  simp only [readBit, hlt, ↓reduceDIte, ← hx, getElem_bitsOf]

/-- Reading one bit fails exactly at the end, with `truncated` at byte offset `bpos / 8`. -/
theorem readBit_nil {b : BitReader} (h : b.remBits = []) :
    b.readBit = .error (Error.truncated b.stage (b.bpos / 8)) := by
  have := length_remBits b; rw [h] at this; simp [bitsLeft] at this
  simp [readBit]; omega

/-- **Link to the bit list**: reading `k ≤ bitsLeft` bits returns the number the first `k`
bits of `remBits` denote and leaves the rest, `k` bits further, with the same buffer, end
and stage. -/
theorem readBitsAux_ok (k : Nat) : ∀ (b : BitReader) (acc : Nat), k ≤ b.bitsLeft →
    ∃ b', BitSource.readBitsAux b acc k = .ok (bitsToNat acc (b.remBits.take k), b') ∧
      b'.remBits = b.remBits.drop k ∧ b'.bpos = b.bpos + k ∧
      b'.data = b.data ∧ b'.stop = b.stop ∧ b'.stage = b.stage := by
  induction k with
  | zero => intro b acc _; exact ⟨b, by simp [BitSource.readBitsAux, bitsToNat], by simp,
      rfl, rfl, rfl, rfl⟩
  | succ k ih =>
    intro b acc hk
    cases hrb : b.remBits with
    | nil => have := length_remBits b; rw [hrb] at this; simp at this; omega
    | cons x rest =>
      obtain ⟨b1, h1, hr1, hp1, hd1, hs1, hg1⟩ := readBit_cons hrb
      have hk1 : k ≤ b1.bitsLeft := by
        have := length_remBits b; have := length_remBits b1
        rw [hrb] at *; rw [hr1] at *; simp at *; omega
      obtain ⟨b2, h2, hr2, hp2, hd2, hs2, hg2⟩ := ih b1 (2 * acc + (if x then 1 else 0)) hk1
      refine ⟨b2, ?_, by rw [hr2, hr1]; simp, by omega, hd2.trans hd1, hs2.trans hs1,
        hg2.trans hg1⟩
      simp only [BitSource.readBitsAux, BitSource.readBit]
      rw [h1]
      simp only
      rw [h2, hr1]
      simp [bitsToNat]

/-- **Link to the bit list**: `readBits k` with `k ≤ bitsLeft` returns the first `k` bits of
`remBits` as a number and advances by exactly `k` bits. -/
theorem readBits_ok {b : BitReader} {k : Nat} (hk : k ≤ b.bitsLeft) :
    ∃ b', b.readBits k = .ok (bitsToNat 0 (b.remBits.take k), b') ∧
      b'.remBits = b.remBits.drop k ∧ b'.bpos = b.bpos + k ∧
      b'.data = b.data ∧ b'.stop = b.stop ∧ b'.stage = b.stage :=
  readBitsAux_ok k b 0 hk

/-- `peekBits k` with `k ≤ bitsLeft` is the number the first `k` remaining bits denote. -/
theorem peekBits_ok {b : BitReader} {k : Nat} (hk : k ≤ b.bitsLeft) :
    b.peekBits k = .ok (bitsToNat 0 (b.remBits.take k)) := by
  obtain ⟨b', h, -⟩ := readBits_ok hk
  simp [peekBits, h]

/-- The bits of the range from absolute bit position `i` to the end (`remBits` at `i`). -/
def remFrom (b : BitReader) (i : Nat) : List Bool :=
  ((bitsOf b.data).drop i).take (8 * b.stop - i)

/-- `remFrom` unfolds one bit: inside the range it is `bitAtPad i` followed by the rest;
past the end it is empty. -/
theorem remFrom_eq (b : BitReader) (i : Nat) :
    b.remFrom i = if i < 8 * b.stop then b.bitAtPad i :: b.remFrom (i + 1) else [] := by
  have hs := b.stop_le
  by_cases hi : i < 8 * b.stop
  · have hlen : i < (bitsOf b.data).length := by rw [length_bitsOf]; omega
    have hm : 8 * b.stop - i = (8 * b.stop - (i + 1)) + 1 := by omega
    simp only [hi, ↓reduceIte, remFrom, bitAtPad, ↓reduceDIte]
    rw [List.drop_eq_getElem_cons hlen, hm, List.take_succ_cons, getElem_bitsOf]
  · simp only [hi, ↓reduceIte, remFrom]
    rw [show 8 * b.stop - i = 0 by omega, List.take_zero]

/-- Zero-padded lookahead from any position: the number the first `k` bits of the range from
`i`, padded with zeros, denote. -/
theorem peekBitsPadAux_eq (b : BitReader) (k : Nat) : ∀ (i acc : Nat),
    b.peekBitsPadAux i acc k = bitsToNat acc ((b.remFrom i ++ List.replicate k false).take k) := by
  induction k with
  | zero => intro i acc; simp [peekBitsPadAux, bitsToNat]
  | succ k ih =>
    intro i acc
    rw [remFrom_eq]
    by_cases hi : i < 8 * b.stop
    · simp only [hi, ↓reduceIte, peekBitsPadAux, ih, List.cons_append, List.take_succ_cons]
      have ht : List.take k (b.remFrom (i + 1) ++ List.replicate (k + 1) false) =
          List.take k (b.remFrom (i + 1) ++ List.replicate k false) := by
        rw [List.replicate_succ', ← List.append_assoc,
          List.take_append_of_le_length (by simp)]
      simp only [bitsToNat, List.foldl_cons] at ht ⊢
      rw [ht]
    · have hp : b.bitAtPad i = false := by simp [bitAtPad, hi]
      have hn : b.remFrom (i + 1) = [] := by rw [remFrom_eq]; simp; omega
      simp only [hi, ↓reduceIte, peekBitsPadAux, ih, hn, hp, List.nil_append,
        List.replicate_succ, List.take_succ_cons]
      simp [bitsToNat]

/-- **Zero-padded lookahead**: `peekBitsPad k` is the number the first `k` remaining bits
denote, the missing ones (past the end) read as 0. With `k ≤ bitsLeft` it equals
`peekBits k`. -/
theorem peekBitsPad_eq (b : BitReader) (k : Nat) :
    b.peekBitsPad k = bitsToNat 0 ((b.remBits ++ List.replicate k false).take k) :=
  peekBitsPadAux_eq b k b.bpos 0

/-- A successful `skipBits n` advances by exactly `n` bits and drops `n` remaining bits. -/
theorem skipBits_spec {b b' : BitReader} {n : Nat} (h : b.skipBits n = .ok b') :
    b'.bpos = b.bpos + n ∧ b'.data = b.data ∧ b'.stop = b.stop ∧ b'.stage = b.stage ∧
      b'.remBits = b.remBits.drop n := by
  unfold skipBits at h; split at h
  · cases h
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    simp only [remBits, List.drop_take, List.drop_drop]
    congr 1 <;> omega
  · cases h

/-- `skipBits n` succeeds exactly when at least `n` bits remain. -/
theorem skipBits_ok_iff (b : BitReader) (n : Nat) :
    (∃ b', b.skipBits n = .ok b') ↔ n ≤ b.bitsLeft := by
  have := b.bpos_le
  unfold skipBits bitsLeft; split <;> simp <;> omega

/-- `alignToByte` moves to the next multiple of 8 (at most 7 bits on), keeps buffer, end
and stage, and is the identity on an aligned reader. -/
theorem alignToByte_spec (b : BitReader) :
    b.alignToByte.bpos % 8 = 0 ∧ b.bpos ≤ b.alignToByte.bpos ∧ b.alignToByte.bpos < b.bpos + 8 ∧
      b.alignToByte.data = b.data ∧ b.alignToByte.stop = b.stop ∧
      b.alignToByte.stage = b.stage ∧ (b.bpos % 8 = 0 → b.alignToByte.bpos = b.bpos) := by
  refine ⟨?_, ?_, ?_, rfl, rfl, rfl, ?_⟩ <;> simp only [alignToByte] <;> omega

/-- After `alignToByte`, `toReader` resumes byte reading at the next whole byte
`bytePos = ⌈bpos / 8⌉`, over the same buffer and end. -/
theorem toReader_alignToByte (b : BitReader) (s : Stage) :
    (b.alignToByte.toReader s).pos = b.bytePos ∧ (b.alignToByte.toReader s).stop = b.stop ∧
      (b.alignToByte.toReader s).data = b.data := by
  refine ⟨?_, rfl, rfl⟩
  simp only [alignToByte, toReader, bytePos]; omega

/-- `ofReader` then `toReader` returns to the same byte position. -/
theorem toReader_ofReader (r : Reader) (s s' : Stage) :
    ((ofReader r s).toReader s').pos = r.pos ∧ ((ofReader r s).toReader s').stop = r.stop ∧
      ((ofReader r s).toReader s').data = r.data := by
  refine ⟨?_, rfl, rfl⟩
  simp only [ofReader, toReader]; omega

/-- **Bytes to bits**: a bit reader started on a byte reader holding exactly the bytes `l`
has exactly the bits `bitsOfList l` left. -/
theorem remBits_ofReader {r : Reader} {l : List UInt8} (h : Rd r l) (s : Stage) :
    (ofReader r s).remBits = bitsOfList l := by
  have hs := r.stop_le
  have h1 := h.1
  apply List.ext_getElem
  · rw [length_remBits, length_bitsOfList]; simp [bitsLeft, ofReader]; omega
  · intro i hi hi'
    have hl := length_remBits (ofReader r s)
    simp only [bitsLeft, ofReader] at hl
    simp only [remBits, ofReader, List.getElem_take, List.getElem_drop]
    rw [getElem_bitsOf, getElem_bitsOfList]
    have e1 : (8 * r.pos + i) / 8 = r.pos + i / 8 := by omega
    have e2 : (8 * r.pos + i) % 8 = i % 8 := by omega
    simp only [e2]
    congr 1
    have hi8 : i / 8 < l.length := by rw [length_bitsOfList] at hi'; omega
    rw [← rd_get h (i / 8) hi8 (by omega)]
    simp only [e1]

/-- A bit reader over a packed byte list has exactly the bits of that list left. -/
theorem remBits_ofByteArray (l : List UInt8) (s : Stage) :
    (ofByteArray (pack l) s).remBits = bitsOfList l :=
  remBits_ofReader (rd_ofByteArray l .segment) s

/-! ### Simulation: a `BitReader` and the `BitList` of its remaining bits -/

/-- `Sim b s`: the bit reader `b` and the bit list `s` have the same remaining bits, bit
position and stage, so every read gives the same result and error on both. -/
def Sim (b : BitReader) (s : BitList) : Prop :=
  b.remBits = s.bits ∧ b.bpos = s.bpos ∧ b.stage = s.stage

/-- A reader simulates its own `toBitList`. -/
theorem sim_toBitList (b : BitReader) : Sim b b.toBitList := ⟨rfl, rfl, rfl⟩

/-- One bit read on related sources: both fail with the same error, or both return the same
bit and related successors. -/
theorem Sim.readBit {b : BitReader} {s : BitList} (h : Sim b s) :
    (∃ e, b.readBit = .error e ∧ s.readBit = .error e) ∨
    (∃ x b' s', b.readBit = .ok (x, b') ∧ s.readBit = .ok (x, s') ∧ Sim b' s') := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨bits, bpos, st⟩ := s
  simp only at h1 h2 h3
  cases bits with
  | nil =>
    left
    refine ⟨_, readBit_nil h1, ?_⟩
    simp [BitList.readBit, h2, h3]
  | cons x rest =>
    right
    obtain ⟨b', hb, hr, hp, -, -, hg⟩ := readBit_cons h1
    refine ⟨x, b', _, hb, rfl, hr, by simp [hp, h2], by simp [hg, h3]⟩

/-- `k` bits read through the generic `BitSource.readBitsAux` on related sources: the same
result and error on both, and related successors. -/
theorem Sim.readBitsAux (k : Nat) : ∀ {b : BitReader} {s : BitList} (acc : Nat), Sim b s →
    (∃ e, BitSource.readBitsAux b acc k = .error e ∧ BitSource.readBitsAux s acc k = .error e) ∨
    (∃ v b' s', BitSource.readBitsAux b acc k = .ok (v, b') ∧
      BitSource.readBitsAux s acc k = .ok (v, s') ∧ Sim b' s') := by
  induction k with
  | zero => intro b s acc h; right; exact ⟨acc, b, s, rfl, rfl, h⟩
  | succ k ih =>
    intro b s acc h
    simp only [BitSource.readBitsAux, BitSource.readBit]
    rcases h.readBit with ⟨e, h1, h2⟩ | ⟨x, b', s', h1, h2, h3⟩
    · left; exact ⟨e, by rw [h1], by rw [h2]⟩
    · rw [h1, h2]; exact ih _ h3

/-- `readBits k` on a bit reader and on a related bit list agree: same value or same error,
and related successors. -/
theorem Sim.readBits {b : BitReader} {s : BitList} (k : Nat) (h : Sim b s) :
    (∃ e, b.readBits k = .error e ∧ BitSource.readBits s k = .error e) ∨
    (∃ v b' s', b.readBits k = .ok (v, b') ∧ BitSource.readBits s k = .ok (v, s') ∧
      Sim b' s') :=
  Sim.readBitsAux k 0 h

end BitReader

end JBIG2
