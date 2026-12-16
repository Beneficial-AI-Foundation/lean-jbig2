import JBIG2.File
import JBIG2Spec.Resources.Header

/-!
# Per-segment parser resources (Plan §4 S3, T.88 7.2.7 and Annex D)

Count one dispatch per scan position (including the final stop test), one
fixed block for the known length or the generic prefix, and a skip block
only when a length was obtained. A dispatch probes at most two bytes.
Payloads remain slices of the original reader, with no list requests.
Successful reads leave credit for every byte remaining in the slice,
so a loop can pay for all scans from one input-length allowance.
-/

namespace JBIG2.Resources

/-- Return the exact end-marker search result and number of dispatches. -/
def meteredScanEnd (d : ByteArray) (stop : Nat) (hs : stop ≤ d.size) (m0 m1 : UInt8) :
    Nat → Nat → Option Nat × Nat
  | 0, _ => (none, 1)
  | fuel+1, q =>
    if h : q + 6 ≤ stop then
      if d.get q (by omega) == m0 && d.get (q+1) (by omega) == m1 then (some q, 1)
      else
        let tail := meteredScanEnd d stop hs m0 m1 fuel (q+1)
        (tail.1, tail.2 + 1)
    else (none, 1)

/-- A successful search tests exactly through the marker. Failure visits
each eligible position or exhausts its fuel, then dispatches once more. -/
theorem scanEnd_bound (d : ByteArray) (stop : Nat) (hs : stop ≤ d.size)
    (m0 m1 : UInt8) (fuel q : Nat) :
    let s := meteredScanEnd d stop hs m0 m1 fuel q
    s.1 = scanEnd d stop hs m0 m1 fuel q ∧
    s.2 ≤ stop - (q+5) + 1 ∧
    (s.1 = none → s.2 = min fuel (stop - (q+5)) + 1) ∧
    ∀ p, s.1 = some p → q ≤ p ∧ p+6 ≤ stop ∧ q + s.2 = p+1 := by
  induction fuel generalizing q with
  | zero => simp [meteredScanEnd, scanEnd]
  | succ fuel ih =>
    simp only [meteredScanEnd, scanEnd]
    split
    · split
      · simp; omega
      · obtain ⟨eq, bound, fail, ok⟩ := ih (q+1)
        simp only
        refine ⟨eq, by omega, ?_, ?_⟩
        · intro he
          have := fail he
          omega
        · intro p hp
          obtain ⟨_, _, _⟩ := ok p hp
          omega
    · simp; omega

private def unknownStart (r : Reader) : Except Error (Nat × Reader) := do
  let s ← r.skip 17
  let (fl, t) ← s.u8
  let z ← t.skip (unknownAtBytes fl)
  pure (fl, z)

private def marker (fl : Nat) : UInt8 × UInt8 :=
  if fl % 2 = 1 then (0x00, 0x00) else (0xFF, 0xAC)

/-- Unknown-length scan after the region header, flags and adaptive pixels.
The four-byte row count must fit after the delimiter. -/
def meteredUnknown (r : Reader) : HeaderMeter Nat :=
  match unknownStart r with
  | .error e => ⟨.error e, 1, 0⟩
  | .ok (fl, z) =>
    let pair := marker fl
    let s := meteredScanEnd z.data z.stop z.stop_le pair.1 pair.2 (z.remaining + 1) z.pos
    let out := match s.1 with
      | none => Except.error (Error.truncated .file r.pos)
      | some q => Except.ok (q + 6 - r.pos)
    ⟨out, 1 + s.2, 0⟩

/-- Agreement for MMR and arithmetic coding, before any semantic decoding. -/
theorem meteredUnknown_eq (r : Reader) : (meteredUnknown r).out = unknownLength r := by
  simp only [meteredUnknown, unknownStart, unknownLength, bind, Except.bind, pure, Except.pure]
  cases r.skip 17 with
  | error e => rfl
  | ok s =>
    simp only
    cases s.u8 with
    | error e => rfl
    | ok p =>
      obtain ⟨fl, t⟩ := p
      simp only
      cases t.skip (unknownAtBytes fl) with
      | error e => rfl
      | ok z =>
        simp only [marker, (scanEnd_bound _ _ _ _ _ _ _).1]
        split <;> rename_i he <;> rw [he] <;> rfl

/-- An error offset can denote the end of the current reader but cannot
point outside its slice. -/
def InSlice (r : Reader) (e : Error) : Prop := r.pos ≤ e.offset ∧ e.offset ≤ r.stop

private theorem back {r z : Reader} {n : Nat} {e : Error} (h : Adv r z n)
    (he : InSlice z e) : InSlice r e := by
  obtain ⟨a, b, _⟩ := h
  unfold InSlice at *
  omega

private theorem skip_err {r : Reader} {n : Nat} {e : Error}
    (he : r.skip n = .error e) : InSlice r e ∧ e.kind = .truncated := by
  unfold Reader.skip at he
  split at he <;> cases he
  exact ⟨⟨Nat.le_refl _, r.pos_le⟩, rfl⟩

private theorem byte_err {r : Reader} {e : Error}
    (he : r.u8 = .error e) : InSlice r e ∧ e.kind = .truncated := by
  unfold Reader.u8 at he
  split at he <;> cases he
  exact ⟨⟨Nat.le_refl _, r.pos_le⟩, rfl⟩

private theorem byte_adv {r s : Reader} {v : Nat} (h : r.u8 = .ok (v, s)) :
    Adv r s 1 := by
  obtain ⟨a, b, c, d, _⟩ := Reader.u8_spec h
  exact ⟨a,b,c,d⟩

private theorem start_ok {r s : Reader} {fl : Nat} (h : unknownStart r = .ok (fl, s)) :
    Adv r s (18 + unknownAtBytes fl) := by
  simp only [unknownStart, bind, Except.bind, pure, Except.pure] at h
  split at h
  · contradiction
  rename_i h1
  split at h
  · contradiction
  rename_i h2
  split at h
  · contradiction
  rename_i h3
  cases h
  exact Adv.trans (Adv.trans (Reader.skip_spec h1) (byte_adv h2)) (Reader.skip_spec h3)

private theorem start_err {r : Reader} {e : Error} (h : unknownStart r = .error e) :
    InSlice r e ∧ e.kind = .truncated := by
  simp only [unknownStart, bind, Except.bind, pure, Except.pure] at h
  split at h
  · rename_i he
    cases h
    exact skip_err he
  rename_i h1
  split at h
  · rename_i he
    cases h
    exact ⟨back (Reader.skip_spec h1) (byte_err he).1, (byte_err he).2⟩
  rename_i h2
  split at h
  · rename_i he
    cases h
    exact ⟨back (Adv.trans (Reader.skip_spec h1) (byte_adv h2)) (skip_err he).1, (skip_err he).2⟩
  contradiction

/-- All scan work fits the slice, and a success pays for itself entirely
from the returned length. The minimum includes 18 header and 6 trailer bytes. -/
theorem unknownLength_bound (r : Reader) :
    (meteredUnknown r).steps ≤ r.remaining + 1 ∧ (meteredUnknown r).cells = 0 ∧
    (∀ e, unknownLength r = .error e → InSlice r e ∧ e.kind = .truncated) ∧
    ∀ n, unknownLength r = .ok n → 24 ≤ n ∧ n ≤ r.remaining ∧ (meteredUnknown r).steps ≤ n := by
  rw [← meteredUnknown_eq]
  unfold meteredUnknown
  cases he : unknownStart r with
  | error e =>
    simp [start_err he]
  | ok p =>
    obtain ⟨fl, z⟩ := p
    obtain ⟨pos, stop, _⟩ := start_ok he
    have := z.pos_le
    obtain ⟨_, bound, _, ok⟩ := scanEnd_bound z.data z.stop z.stop_le
      (marker fl).1 (marker fl).2 (z.remaining+1) z.pos
    simp only
    refine ⟨by have : r.remaining = r.stop - r.pos := rfl; omega, trivial, ?_, ?_⟩
    · intro e herr
      split at herr
      · cases herr
        exact ⟨⟨Nat.le_refl _, r.pos_le⟩, rfl⟩
      · contradiction
    · intro n hn
      split at hn
      · contradiction
      rename_i q hq
      obtain ⟨_, _, _⟩ := ok q hq
      cases hn
      have : r.remaining = r.stop - r.pos := rfl
      omega

/-- Known lengths are merely returned and need not yet fit the slice. -/
def meteredLength (hd : SegmentHeader) (r : Reader) : HeaderMeter Nat :=
  match hd.dataLength with
  | some n => ⟨.ok n, 1, 0⟩
  | none => meteredUnknown r

/-- Agreement and cost of length determination before checking a declared length. -/
theorem dataLengthAt_bound (hd : SegmentHeader) (r : Reader) :
    (meteredLength hd r).out = dataLengthAt hd r ∧
    (meteredLength hd r).steps ≤ r.remaining + 1 ∧ (meteredLength hd r).cells = 0 ∧
    (∀ e, dataLengthAt hd r = .error e → InSlice r e ∧ e.kind = .truncated) ∧
    ∀ n, dataLengthAt hd r = .ok n → (meteredLength hd r).steps ≤ n + 1 := by
  unfold meteredLength dataLengthAt
  cases hd.dataLength with
  | some n => simp
  | none =>
    obtain ⟨cost, cells, err, ok⟩ := unknownLength_bound r
    exact ⟨meteredUnknown_eq r, cost, cells, err, fun n h => Nat.le.step (ok n h).2.2⟩

/-- Count the final checked skip even when the declared length exceeds the slice. -/
def meteredData (hd : SegmentHeader) (r : Reader) : HeaderMeter (Nat × Reader) :=
  let m := meteredLength hd r
  match m.out with
  | .error e => ⟨.error e, m.steps, m.cells⟩
  | .ok n => ⟨(r.skip n).map (fun z => (n, z)), m.steps + 1, m.cells⟩

/-- Exact readData outcome, including failure of the checked skip. -/
theorem meteredData_eq (hd : SegmentHeader) (r : Reader) :
    (meteredData hd r).out = readData hd r := by
  simp only [meteredData, (dataLengthAt_bound _ _).1, readData, bind, Except.bind]
  cases dataLengthAt hd r with
  | error e => rfl
  | ok n => cases r.skip n <;> rfl

/-- Data-loop budget. No payload is copied. A failure is truncated at an
offset within the current reader. A success reserves all unconsumed bytes. -/
theorem readData_bound (hd : SegmentHeader) (r : Reader) :
    (meteredData hd r).steps ≤ r.remaining + 2 ∧ (meteredData hd r).cells = 0 ∧
    (∀ e, readData hd r = .error e → InSlice r e ∧ e.kind = .truncated) ∧
    ∀ n z, readData hd r = .ok (n,z) →
      Adv r z n ∧ n ≤ r.remaining ∧ (meteredData hd r).steps + z.remaining ≤ r.remaining + 2 := by
  rw [← meteredData_eq]
  obtain ⟨eq, cost, cells, err, ok⟩ := dataLengthAt_bound hd r
  simp only [meteredData, eq, cells]
  cases he : dataLengthAt hd r with
  | error e =>
    simp only
    refine ⟨by omega, trivial, ?_, by simp⟩
    intro a ha
    cases ha
    exact err _ he
  | ok n =>
    have steps := ok n he
    simp only
    refine ⟨by omega, trivial, ?_, ?_⟩
    · intro e herr
      cases hs : r.skip n with
      | error a => rw [hs] at herr; cases herr; exact skip_err hs
      | ok s => rw [hs] at herr; contradiction
    · intro k z hz
      cases hs : r.skip n with
      | error e => rw [hs] at hz; contradiction
      | ok s =>
        rw [hs] at hz
        cases hz
        have adv := Reader.skip_spec hs
        refine ⟨adv, ?_⟩
        obtain ⟨a, b, _⟩ := adv
        have := z.pos_le
        unfold Reader.remaining
        omega

/-! ## Header error positions -/

private def LocalErrors {α : Type} (r : Reader) (x : Except Error α) : Prop :=
  ∀ e, x = .error e → InSlice r e

private theorem thenRead {α β : Type} {r : Reader} {x : Except Error (α × Reader)}
    {f : α × Reader → Except Error β} {n : Nat}
    (err : LocalErrors r x) (adv : ∀ {a s}, x = .ok (a, s) → Adv r s n)
    (rest : ∀ a s, x = .ok (a,s) → LocalErrors s (f (a,s))) :
    LocalErrors r (x >>= f) := by
  intro e he
  cases hx : x with
  | error a =>
    rw [hx] at he
    cases he
    exact err _ hx
  | ok p =>
    obtain ⟨a, s⟩ := p
    rw [hx] at he
    exact back (adv hx) (rest a s hx _ he)

private theorem pure_ok {α : Type} {r : Reader} (v : α) :
    LocalErrors r (pure v) := by
  intro e h
  contradiction

private theorem local8 (r : Reader) : LocalErrors r r.u8 := fun _ h => (byte_err h).1

private theorem local16 (r : Reader) : LocalErrors r r.u16 := by
  intro e he
  unfold Reader.u16 at he
  split at he <;> cases he
  exact ⟨Nat.le_refl _, r.pos_le⟩

private theorem local32 (r : Reader) : LocalErrors r r.u32 := by
  intro e he
  rw [(Reader.u32_error he).1]
  exact ⟨Nat.le_refl _, r.pos_le⟩

private theorem adv16 {r s : Reader} {v : Nat} (h : r.u16 = .ok (v,s)) : Adv r s 2 := by
  obtain ⟨a,b,c,d,_⟩ := Reader.u16_spec h
  exact ⟨a,b,c,d⟩

private theorem adv32 {r s : Reader} {v : Nat} (h : r.u32 = .ok (v,s)) : Adv r s 4 := by
  obtain ⟨a,b,c,d,_⟩ := Reader.u32_spec h
  exact ⟨a,b,c,d⟩

private theorem localRetention (k : Nat) (r : Reader) : LocalErrors r (readRetention k r) := by
  induction k generalizing r with
  | zero => exact pure_ok _
  | succ k ih =>
    rw [readRetention]
    apply thenRead (local8 _) byte_adv
    intro b s _
    apply thenRead (ih s) (fun h => (readRetention_spec h).2)
    intro xs t _
    exact pure_ok _

private theorem localRefs (n k : Nat) (r : Reader) : LocalErrors r (readRefs n k r) := by
  induction k generalizing r with
  | zero => exact pure_ok _
  | succ k ih =>
    rw [readRefs]
    have err : LocalErrors r (readRefNum n r) := by
      unfold readRefNum
      split
      · exact local8 _
      split
      · exact local16 _
      · exact local32 _
    apply thenRead err readRefNum_spec
    intro v s _
    apply thenRead (ih s) (fun h => (readRefs_spec h).2)
    intro vs t _
    exact pure_ok _

private theorem localCount (L : Limits) (r : Reader) : LocalErrors r (readCount L r) := by
  intro e he
  simp only [readCount, bind, Except.bind, pure, Except.pure] at he
  split at he
  · rename_i h
    cases he
    exact local8 _ _ h
  rename_i h1
  have a := byte_adv h1
  split at he
  · split at he
    · rename_i h
      cases he
      exact back a (local8 _ _ h)
    rename_i h2
    have b := a.trans (byte_adv h2)
    split at he
    · rename_i h
      cases he
      exact back b (local16 _ _ h)
    rename_i h3
    have c := b.trans (adv16 h3)
    split at he
    · rename_i h
      cases he
      rw [(Limits.check_error h).1]
      exact ⟨Nat.le_refl _, r.pos_le⟩
    split at he
    · rename_i h
      cases he
      exact back c (localRetention _ _ _ h)
    contradiction
  split at he
  · split at he
    · rename_i h
      cases he
      rw [(Limits.check_error h).1]
      exact ⟨Nat.le_refl _, r.pos_le⟩
    contradiction
  cases he
  exact ⟨Nat.le_refl _, r.pos_le⟩

/-- Even malformed counts and illegal unknown lengths have offsets inside
the slice. The length error points to the start of the four-byte field. -/
theorem parseHeader_offset {L : Limits} {r : Reader} {e : Error}
    (err : parseHeader L r = .error e) : InSlice r e := by
  suffices LocalErrors r (parseHeader L r) from this e err
  unfold parseHeader
  apply thenRead (local32 _) adv32
  intro n s _
  apply thenRead (local8 _) byte_adv
  intro fl t _
  intro a ha
  simp only [bind, Except.bind, pure, Except.pure] at ha
  split at ha
  · rename_i h
    cases ha
    exact localCount _ _ _ h
  rename_i hc
  have v := (readCount_spec hc).2.2.2
  apply back v
  split at ha
  · rename_i h
    cases ha
    exact localRefs _ _ _ _ h
  rename_i hr
  apply back (readRefs_spec hr).2
  split at ha
  · rename_i h
    cases ha
    unfold readPage at h
    split at h
    · exact local32 _ _ h
    · exact local8 _ _ h
  rename_i hp
  apply back (readPage_spec hp)
  split at ha
  · rename_i h
    cases ha
    exact local32 _ _ h
  split at ha
  · cases ha
    exact ⟨Nat.le_refl _, Reader.pos_le _⟩
  contradiction

/-! ## Sequential and embedded segments -/

/-- The per-segment charge beyond the scan allowance. -/
def segmentSteps (L : Limits) : Nat := headerSteps L + 2

/-- A header followed by its data. Charge the header even if the payload
length is invalid. Keep source, header and data offsets in the result. -/
def meteredSegment (L : Limits) (src : Source) (r : Reader) : HeaderMeter (Segment × Reader) :=
  let h := meteredHeader L r
  match h.out with
  | .error e => ⟨.error e, h.steps, h.cells⟩
  | .ok (hd, s) =>
    let d := meteredData hd s
    let result := d.out.map fun (n, z) =>
      ({ header := hd, source := src, headerStart := r.pos, dataStart := s.pos, dataLen := n }, z)
    ⟨result, h.steps + d.steps, h.cells + d.cells⟩

/-- Exact agreement for both sources, including all malformed and truncated inputs. -/
theorem meteredSegment_eq (L : Limits) (src : Source) (r : Reader) :
    (meteredSegment L src r).out = readSegment L src r := by
  simp only [meteredSegment, meteredHeader_eq, readSegment, bind, Except.bind, pure, Except.pure]
  cases parseHeader L r with
  | error e => rfl
  | ok p =>
    obtain ⟨hd, s⟩ := p
    simp only [meteredData_eq]
    cases readData hd s <;> rfl

/-- Header and payload positions and retained list sizes, for use when
appending the segment to a parser accumulator. -/
structure SegmentSpan (L : Limits) (src : Source) (r : Reader) (s : Segment) (z : Reader) : Prop where
  /-- Header fits the reference budget. -/
  header : HeaderFits L s.header
  /-- Source selected by the caller. -/
  source : s.source = src
  /-- Start of the header. -/
  start : s.headerStart = r.pos
  /-- The data immediately follows the encoded header. -/
  payload : s.dataStart = r.pos + s.header.encodedSize
  /-- The end is exactly the next reader position. -/
  finish : s.dataStart + s.dataLen = z.pos
  /-- All bytes are within the current reader's end. -/
  within : s.dataStart + s.dataLen ≤ r.stop
  /-- Exact advance with no buffer, end or stage change. -/
  advance : Adv r z (s.header.encodedSize + s.dataLen)

/-- Per-segment resources for sequential and embedded loops. The final two
clauses account for failures and for the unused input on success. -/
theorem readSegment_bound (L : Limits) (src : Source) (r : Reader) :
    (meteredSegment L src r).steps ≤ r.remaining + segmentSteps L ∧
    (meteredSegment L src r).cells ≤ headerCells L ∧
    (∀ e, readSegment L src r = .error e → InSlice r e) ∧
    ∀ s z, readSegment L src r = .ok (s,z) →
      SegmentSpan L src r s z ∧
      (meteredSegment L src r).steps + z.remaining ≤ r.remaining + segmentSteps L := by
  rw [← meteredSegment_eq]
  obtain ⟨head, cells, fits⟩ := parseHeader_bound L r
  simp only [meteredSegment, meteredHeader_eq, segmentSteps]
  cases he : parseHeader L r with
  | error e =>
    simp only
    refine ⟨by omega, cells, ?_, by simp⟩
    intro a ha
    cases ha
    exact parseHeader_offset he
  | ok p =>
    obtain ⟨hd, t⟩ := p
    have adv := (parseHeader_spec he).1
    have rem : t.remaining ≤ r.remaining := by
      obtain ⟨a,b,_⟩ := adv
      unfold Reader.remaining
      omega
    obtain ⟨data, noCells, err, ok⟩ := readData_bound hd t
    simp only [meteredData_eq, noCells, Nat.add_zero]
    refine ⟨by omega, cells, ?_, ?_⟩
    · intro e herr
      cases hh : readData hd t with
      | error a =>
        rw [hh] at herr
        cases herr
        exact back adv (err _ hh).1
      | ok p => rw [hh] at herr; contradiction
    · intro s z hz
      cases hh : readData hd t with
      | error e => rw [hh] at hz; contradiction
      | ok p =>
        obtain ⟨n, u⟩ := p
        obtain ⟨a, _, cost⟩ := ok n u hh
        rw [hh] at hz
        simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at hz
        obtain ⟨rfl,rfl⟩ := hz
        refine ⟨⟨fits _ _ he, rfl, rfl, adv.1, a.1.symm, ?_, adv.trans a⟩, by omega⟩
        simp only
        have := u.pos_le
        rw [← a.1, ← adv.2.1, ← a.2.1]
        exact this

/-- Move a successful sequential or embedded read into the source-indexed
invariant used by the file parser. -/
theorem SegmentSpan.fits {L : Limits} {src : Source} {r z : Reader} {s : Segment}
    {inp : Input} (h : SegmentSpan L src r s z) (data : r.data = inp.buffer src) :
    s.Fits inp := by
  rw [Segment.Fits, h.source, ← data]
  exact Nat.le_trans h.within r.stop_le

/-- A payload obtained from that input is a slice of the same buffer.
In particular its remaining byte count is the measured segment length. -/
theorem SegmentSpan.reader {L : Limits} {src : Source} {r z : Reader} {s : Segment}
    {inp : Input} (h : SegmentSpan L src r s z) (data : r.data = inp.buffer src) :
    ∃ t, inp.dataReader s = .ok t ∧ t.pos = s.dataStart ∧ t.stop = z.pos ∧
      t.data = r.data ∧ t.remaining = s.dataLen := by
  obtain ⟨t, read, pos, stop, arr⟩ := dataReader_ok (h.fits data)
  refine ⟨t, read, pos, stop.trans h.finish, ?_, ?_⟩
  · rw [arr, h.source, data]
  · rw [Reader.remaining, pos, stop]
    omega

end JBIG2.Resources
