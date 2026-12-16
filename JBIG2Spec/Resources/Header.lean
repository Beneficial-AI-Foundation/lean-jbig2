import JBIG2.Segment
import JBIG2Spec.Resources.Bitmap

/-!
# Segment header resources (Plan §4 S3, T.88 7.2.2–7)

Charge one step per dispatch in each recursive list reader (including
the base or failed read), one each for the fixed number/flags prefix,
count prefix, limit check and page/length suffix. Each block reads at
most eight bytes. Charge list-cell requests separately, including both
the eight temporary bits of bitsLSB and their copy by append or take.
These are logical counts before runtime sharing or list reuse.
-/

namespace JBIG2.Resources

/-- Parser result together with work and cumulative list-cell requests.
The counters survive errors. -/
structure HeaderMeter (α : Type) where
  /-- Exact parser result. -/
  out : Except Error α
  /-- Fixed-size blocks and recursive dispatches. -/
  steps : Nat
  /-- List cells constructed, including temporary lists. -/
  cells : Nat

private def listMeter {α : Type} (read : Reader → Except Error (Nat × Reader))
    (cons : Nat → List α → List α) (cost : Nat) : Nat → Reader → HeaderMeter (List α × Reader)
  | 0, r => ⟨.ok ([], r), 1, 0⟩
  | k+1, r =>
    match read r with
    | .error e => ⟨.error e, 1, 0⟩
    | .ok (x, s) =>
      let tail := listMeter read cons cost k s
      match tail.out with
      | .error e => ⟨.error e, 1 + tail.steps, tail.cells⟩
      | .ok (xs, z) => ⟨.ok (cons x xs, z), 1 + tail.steps, cost + tail.cells⟩

/-- Referred numbers are consed only after the tail succeeds. -/
def meteredRefs (number k : Nat) (r : Reader) : HeaderMeter (List Nat × Reader) :=
  listMeter (readRefNum number) List.cons 1 k r

/-- A retention byte constructs a temporary 8-bit list, then appends it. -/
def meteredRetention (k : Nat) (r : Reader) : HeaderMeter (List Bool × Reader) :=
  listMeter Reader.u8 (fun b bs => bitsLSB b ++ bs) 16 k r

/-- Both readers stop on the first failed read, before any list construction.
Every successful dispatch except the base consumes at least one byte. -/
def HeaderListBound {α : Type} (k cost : Nat) (r : Reader)
    (m : HeaderMeter (List α × Reader)) : Prop :=
  m.steps ≤ k + 1 ∧ m.steps ≤ r.remaining + 1 ∧ m.cells ≤ cost * k ∧
  (∀ e, m.out = .error e → e.kind = .truncated ∧ m.cells = 0) ∧
  (∀ p, m.out = .ok p → m.steps = k + 1 ∧ m.cells = cost * k)

private theorem list_bound {α : Type} (read : Reader → Except Error (Nat × Reader))
    (cons : Nat → List α → List α) (cost k : Nat) (r : Reader)
    (err : ∀ r e, read r = .error e → e.kind = .truncated)
    (adv : ∀ r x s, read r = .ok (x, s) → s.remaining < r.remaining) :
    HeaderListBound k cost r (listMeter read cons cost k r) := by
  induction k generalizing r with
  | zero => simp [listMeter, HeaderListBound]
  | succ k ih =>
    rw [listMeter]
    cases he : read r with
    | error e => simp [HeaderListBound, err _ _ he]
    | ok p =>
      obtain ⟨x, s⟩ := p
      have lt := adv _ _ _ he
      obtain ⟨a, b, c, fail, ok⟩ := ih s
      simp only
      cases h : (listMeter read cons cost k s).out with
      | error e =>
        obtain ⟨kind, zero⟩ := fail e h
        simp [HeaderListBound, kind, zero]
        omega
      | ok p =>
        obtain ⟨xs, z⟩ := p
        obtain ⟨n, size⟩ := ok _ h
        simp [HeaderListBound, Nat.mul_succ, n, size, Nat.add_comm]
        omega

private theorem trunc8 {r : Reader} {e : Error} (h : r.u8 = .error e) : e.kind = .truncated := by
  unfold Reader.u8 at h
  split at h <;> cases h
  rfl

private theorem trunc16 {r : Reader} {e : Error} (h : r.u16 = .error e) : e.kind = .truncated := by
  unfold Reader.u16 at h
  split at h <;> cases h
  rfl

private theorem trunc32 {r : Reader} {e : Error} (h : r.u32 = .error e) : e.kind = .truncated := by
  rw [(Reader.u32_error h).1]
  rfl

/-- Reference loop result and bounds, for all three reference widths. -/
theorem readRefs_bound (number k : Nat) (r : Reader) :
    (meteredRefs number k r).out = readRefs number k r ∧
    HeaderListBound k 1 r (meteredRefs number k r) := by
  unfold meteredRefs
  constructor
  · induction k generalizing r with
    | zero => rfl
    | succ k ih =>
      simp only [readRefs, listMeter, bind, Except.bind, pure, Except.pure]
      cases readRefNum number r with
      | error e => rfl
      | ok p =>
        obtain ⟨x, s⟩ := p
        simp only [ih]
        cases readRefs number k s <;> rfl
  · apply list_bound
    · intro s e he
      unfold readRefNum at he
      split at he
      · exact trunc8 he
      split at he
      · exact trunc16 he
      · exact trunc32 he
    · intro s x z he
      obtain ⟨a, b, _⟩ := readRefNum_spec he
      unfold Reader.remaining
      unfold refWidth at a
      have := z.pos_le
      split at a
      · omega
      split at a <;> omega

/-- Retention loop result and bounds, including short input. -/
theorem readRetention_bound (k : Nat) (r : Reader) :
    (meteredRetention k r).out = readRetention k r ∧
    HeaderListBound k 16 r (meteredRetention k r) := by
  unfold meteredRetention
  constructor
  · induction k generalizing r with
    | zero => rfl
    | succ k ih =>
      simp only [readRetention, listMeter, bind, Except.bind, pure, Except.pure]
      cases r.u8 with
      | error e => rfl
      | ok p =>
        obtain ⟨x, s⟩ := p
        simp only [ih]
        cases readRetention k s <;> rfl
  · apply list_bound _ _ _ _ _ (fun _ _ h => trunc8 h)
    intro s x z he
    obtain ⟨a, b, _⟩ := Reader.u8_spec he
    unfold Reader.remaining
    have := z.pos_le
    omega

/-- Count prefix before the guard. Retain the first byte to unpack the short
form only after the count passes. Reserved counts 5 and 6 have no guard. -/
def countPrefix (r : Reader) : Except Error (Bool × Nat × Nat × Reader) := do
  let (c, s) ← r.u8
  if c / 32 = 7 then
    let (d, t) ← s.u8
    let (v, z) ← t.u16
    pure (true, longCount c d v, c, z)
  else if c / 32 ≤ 4 then pure (false, c / 32, c, s)
  else throw (Error.malformed .segment r.pos (c / 32))

private theorem prefix_error {r : Reader} {e : Error} (he : countPrefix r = .error e) :
    e.kind = .truncated ∨ e.kind = .malformed := by
  simp only [countPrefix, bind, Except.bind, pure, Except.pure] at he
  split at he
  · rename_i h
    cases he
    exact .inl (trunc8 h)
  split at he
  · split at he
    · rename_i h
      cases he
      exact .inl (trunc8 h)
    split at he
    · rename_i h
      cases he
      exact .inl (trunc16 h)
    contradiction
  split at he
  · contradiction
  cases he
  exact .inr rfl

/-- Both count forms, including the size guard before retention allocation. -/
def meteredCount (L : Limits) (r : Reader) :
    HeaderMeter ((Bool × Nat × List Bool) × Reader) :=
  match countPrefix r with
  | .error e => ⟨.error e, 1, 0⟩
  | .ok (lf, n, c, s) =>
    match L.check .referredSegments n .segment r.pos with
    | .error e => ⟨.error e, 2, 0⟩
    | .ok () =>
      if lf then
        let m := meteredRetention ((n+8)/8) s
        let out := m.out.map fun (bits, z) => ((true, n, bits), z)
        ⟨out, 2 + m.steps, m.cells⟩
      else ⟨.ok ((false, n, (bitsLSB c).take 5), s), 2, 13⟩

/-- The metered count reader preserves all errors, including malformed
short forms, truncated long counts and truncation in the retention bits. -/
theorem meteredCount_eq (L : Limits) (r : Reader) :
    (meteredCount L r).out = readCount L r := by
  simp only [meteredCount, countPrefix, readCount, bind, Except.bind, pure, Except.pure]
  cases r.u8 with
  | error e => rfl
  | ok p =>
    obtain ⟨c, s⟩ := p
    simp only
    by_cases h7 : c / 32 = 7
    · simp only [ite_eq_left h7]
      cases s.u8 with
      | error e => rfl
      | ok p =>
        obtain ⟨d, t⟩ := p
        simp only
        cases t.u16 with
        | error e => rfl
        | ok p =>
          obtain ⟨v, z⟩ := p
          simp only
          cases L.check .referredSegments (longCount c d v) .segment r.pos with
          | error e => rfl
          | ok u =>
            cases u
            simp only [↓reduceIte, (readRetention_bound _ _).1]
            cases readRetention ((longCount c d v + 8)/8) z <;> rfl
    · simp only [ite_eq_right h7]
      by_cases h4 : c / 32 ≤ 4
      · simp only [ite_eq_left h4]
        cases L.check .referredSegments (c/32) .segment r.pos with
        | error e => rfl
        | ok u => cases u; rfl
      · simp only [ite_eq_right h4]; rfl

/-- Long counts can use at most one retention byte beyond the whole groups
of eight references. The short form has a fixed 5-bit result. -/
theorem readCount_bound (L : Limits) (r : Reader) :
    let m := meteredCount L r
    m.steps ≤ 3 + (L.maxReferredSegments + 8) / 8 ∧
    m.cells ≤ 2 * (L.maxReferredSegments + 8) ∧
    ∀ lf n bits z, readCount L r = .ok ((lf, n, bits), z) →
      n ≤ L.maxReferredSegments ∧ bits.length ≤ n + 8 := by
  rw [← meteredCount_eq]
  simp only [meteredCount]
  cases countPrefix r with
  | error e => simp; omega
  | ok p =>
    obtain ⟨lf, n, c, s⟩ := p
    simp only
    cases h : L.check .referredSegments n .segment r.pos with
    | error e => simp; omega
    | ok u =>
      cases u
      have le : n ≤ L.maxReferredSegments := (L.check_ok_iff ..).mp h
      cases lf with
      | false =>
        simp [bitsLSB]
        omega
      | true =>
        obtain ⟨eq, a, _, cost, _⟩ := readRetention_bound ((n+8)/8) s
        simp only [↓reduceIte, eq]
        refine ⟨by omega, by omega, ?_⟩
        intro lf k bits z hz
        cases he : readRetention ((n+8)/8) s with
        | error e => rw [he] at hz; contradiction
        | ok p =>
          obtain ⟨xs, u⟩ := p
          have len := (readRetention_spec he).1
          rw [he] at hz
          simp only [Except.map] at hz
          cases hz
          exact ⟨le, by omega⟩

/-- A complete, syntactically valid count prefix above the configured cap.
The diagnostic is anchored at the first count byte for both forms. -/
def CountExceeded (L : Limits) (r : Reader) (e : Error) : Prop :=
  ∃ lf n c s, countPrefix r = .ok (lf, n, c, s) ∧ L.maxReferredSegments < n ∧
    e = Error.limitExceeded .referredSegments .segment r.pos n L.maxReferredSegments

private theorem count_excess {L : Limits} {r : Reader} {e : Error}
    (over : CountExceeded L r e) :
    meteredCount L r = ⟨.error e, 2, 0⟩ := by
  obtain ⟨lf, n, c, s, prefixEq, le, rfl⟩ := over
  have err := (L.check_eq_error_iff .referredSegments n .segment r.pos).mpr le
  simp only [meteredCount, prefixEq, err]
  rfl

/-- All limit errors of the count parser, with the exact diagnostic.
Such a failure performs two fixed blocks and builds no list. -/
theorem readCount_limit {L : Limits} {r : Reader} {e : Error} (kind : e.kind = .limitExceeded .referredSegments) :
    readCount L r = .error e ↔ CountExceeded L r e := by
  rw [← meteredCount_eq]
  refine ⟨?_, fun over => by rw [count_excess over]⟩
  intro he
  unfold meteredCount at he
  cases h : countPrefix r with
  | error a =>
    rw [h] at he
    cases he
    rcases prefix_error h with bad | bad <;> rw [bad] at kind <;> contradiction
  | ok p =>
    obtain ⟨lf, n, c, s⟩ := p
    rw [h] at he
    simp only at he
    cases hg : L.check .referredSegments n .segment r.pos with
    | error a =>
      rw [hg] at he
      cases he
      obtain ⟨eq, lt⟩ := check_error_iff _ _ _ _ _ _ |>.mp hg
      exact ⟨lf, n, c, s, h, lt, eq⟩
    | ok u =>
      cases u
      rw [hg] at he
      cases lf
      · contradiction
      · obtain ⟨_, _, _, _, err, _⟩ := readRetention_bound ((n+8)/8) s
        simp only [↓reduceIte, Except.map] at he
        split at he
        · rename_i htail
          cases he
          rw [(err _ htail).1] at kind
          contradiction
        · contradiction

/-- Fixed prefix of the header through the flags byte. -/
def headerStart (r : Reader) : Except Error (Nat × Nat × Reader) := do
  let (n, s) ← r.u32
  let (f, t) ← s.u8
  pure (n, f, t)

private def headerEnd (number flags : Nat) (longForm : Bool) (retention : List Bool)
    (referred : List Nat) (r : Reader) : Except Error (SegmentHeader × Reader) := do
  let (page, r) ← readPage (flags / 64 % 2 = 1) r
  let lenPos := r.pos
  let (len, r) ← r.u32
  if len = 0xFFFFFFFF ∧ flags % 64 ≠ 38 then
    throw (Error.malformed .segment lenPos (flags % 64))
  pure ({ number, type := SegmentType.ofCode (flags % 64),
          deferredNonRetain := flags / 128 % 2 = 1,
          pageAssocLong := flags / 64 % 2 = 1,
          longForm, retention, referred, page,
          dataLength := if len = 0xFFFFFFFF then none else some len }, r)

/-- Count each list reader only when reached. Retention cells remain charged
when the references or the suffix fail. -/
def meteredHeader (L : Limits) (r : Reader) : HeaderMeter (SegmentHeader × Reader) :=
  match headerStart r with
  | .error e => ⟨.error e, 1, 0⟩
  | .ok (n, f, s) =>
    let c := meteredCount L s
    match c.out with
    | .error e => ⟨.error e, 1 + c.steps, c.cells⟩
    | .ok ((lf, count, bits), t) =>
      let refs := meteredRefs n count t
      let k := 1 + c.steps + refs.steps
      let cells := c.cells + refs.cells
      match refs.out with
      | .error e => ⟨.error e, k, cells⟩
      | .ok (xs, z) => ⟨headerEnd n f lf bits xs z, k+1, cells⟩

/-- The metered parser agrees with the packed header parser on every input. -/
theorem meteredHeader_eq (L : Limits) (r : Reader) :
    (meteredHeader L r).out = parseHeader L r := by
  simp only [meteredHeader, headerStart, parseHeader, bind, Except.bind, pure, Except.pure]
  cases r.u32 with
  | error e => rfl
  | ok p =>
    obtain ⟨n, s⟩ := p
    simp only
    cases s.u8 with
    | error e => rfl
    | ok p =>
      obtain ⟨f, t⟩ := p
      simp only [meteredCount_eq]
      cases readCount L t with
      | error e => rfl
      | ok p =>
        obtain ⟨⟨lf, k, bits⟩, z⟩ := p
        simp only [(readRefs_bound _ _ _).1]
        cases readRefs n k z with
        | error e => rfl
        | ok p => cases p; rfl

/-- Uniform dispatch budget for one header, independent of declared lengths. -/
def headerSteps (L : Limits) : Nat :=
  6 + (L.maxReferredSegments + 8) / 8 + L.maxReferredSegments

/-- Worst-case cumulative list construction, including temporary bit lists. -/
def headerCells (L : Limits) : Nat := 2 * (L.maxReferredSegments + 8) + L.maxReferredSegments

/-- Retained list lengths for a parsed header, excluding temporary copies. -/
def HeaderFits (L : Limits) (hd : SegmentHeader) : Prop :=
  hd.referred.length ≤ L.maxReferredSegments ∧
  hd.referred.length + 1 ≤ hd.retention.length ∧
  hd.retention.length ≤ hd.referred.length + 8

private theorem end_shape {n f : Nat} {lf : Bool} {bits : List Bool} {xs : List Nat}
    {z : Reader} {hd : SegmentHeader} {t : Reader}
    (ok : headerEnd n f lf bits xs z = .ok (hd, t)) :
    hd.referred = xs ∧ hd.retention = bits := by
  simp only [headerEnd, bind, Except.bind, pure, Except.pure] at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  split at ok
  · contradiction
  cases ok
  exact ⟨rfl, rfl⟩

/-- Both cumulative bounds apply on every outcome, including late malformation.
On success the retained lists obey the tighter bound without temporary copies. -/
theorem parseHeader_bound (L : Limits) (r : Reader) :
    (meteredHeader L r).steps ≤ headerSteps L ∧
    (meteredHeader L r).cells ≤ headerCells L ∧
    ∀ hd t, parseHeader L r = .ok (hd, t) → HeaderFits L hd := by
  rw [← meteredHeader_eq]
  unfold meteredHeader headerSteps headerCells
  cases headerStart r with
  | error e => simp; omega
  | ok p =>
    obtain ⟨n, f, s⟩ := p
    obtain ⟨a, b, success⟩ := readCount_bound L s
    simp only [meteredCount_eq]
    cases hc : readCount L s with
    | error e =>
      simp only
      exact ⟨by omega, by omega, by simp⟩
    | ok p =>
      obtain ⟨⟨lf, k, bits⟩, z⟩ := p
      obtain ⟨le, len⟩ := success _ _ _ _ hc
      have lower := (readCount_spec hc).2.1
      obtain ⟨eq, c, _, d, _⟩ := readRefs_bound n k z
      simp only [eq]
      cases hx : readRefs n k z with
      | error e =>
        simp only
        exact ⟨by omega, by omega, by simp⟩
      | ok p =>
        obtain ⟨xs, u⟩ := p
        simp only
        refine ⟨by omega, by omega, ?_⟩
        intro hd t ok
        obtain ⟨refs, ret⟩ := end_shape ok
        rw [HeaderFits, refs, ret, (readRefs_spec hx).1]
        exact ⟨le, lower, len⟩

/-- The parser has reached an excessive count after its five fixed bytes. -/
def HeaderExceeded (L : Limits) (r : Reader) (e : Error) : Prop :=
  ∃ n f s, headerStart r = .ok (n, f, s) ∧ CountExceeded L s e

/-- An excessive count fails before either list, with the exact requested
count, limit and count offset (five bytes after the header begins). -/
theorem header_excess {L : Limits} {r : Reader} {e : Error} (over : HeaderExceeded L r e) :
    meteredHeader L r = ⟨.error e, 3, 0⟩ ∧
    e = Error.limitExceeded .referredSegments .segment (r.pos+5) e.a L.maxReferredSegments ∧
    L.maxReferredSegments < e.a := by
  obtain ⟨n, f, s, start, count⟩ := over
  constructor
  · rw [meteredHeader, start]
    simp only [count_excess count]
  · obtain ⟨_, k, _, _, _, le, rfl⟩ := count
    have pos : s.pos = r.pos + 5 := by
      simp only [headerStart, bind, Except.bind, pure, Except.pure] at start
      split at start
      · contradiction
      rename_i h
      have a := (Reader.u32_spec h).1
      split at start
      · contradiction
      rename_i h'
      have b := (Reader.u8_spec h').1
      cases start
      omega
    rw [pos]
    exact ⟨rfl, le⟩

private theorem end_error {n f : Nat} {lf : Bool} {bits : List Bool} {xs : List Nat}
    {z : Reader} {e : Error} (he : headerEnd n f lf bits xs z = .error e) :
    e.kind = .truncated ∨ e.kind = .malformed := by
  simp only [headerEnd, bind, Except.bind, pure, Except.pure] at he
  split at he
  · rename_i h
    cases he
    unfold readPage at h
    split at h
    · exact .inl (trunc32 h)
    · exact .inl (trunc8 h)
  split at he
  · rename_i h
    cases he
    exact .inl (trunc32 h)
  split at he
  · cases he
    exact .inr rfl
  contradiction

/-- Exact characterization of the segment header's reference limit error. -/
theorem parseHeader_limit {L : Limits} {r : Reader} {e : Error}
    (kind : e.kind = .limitExceeded .referredSegments) :
    parseHeader L r = .error e ↔ HeaderExceeded L r e := by
  rw [← meteredHeader_eq]
  refine ⟨?_, fun over => by rw [(header_excess over).1]⟩
  intro he
  unfold meteredHeader at he
  cases hs : headerStart r with
  | error a =>
    rw [hs] at he
    cases he
    simp only [headerStart, bind, Except.bind, pure, Except.pure] at hs
    split at hs
    · rename_i h
      cases hs
      rw [trunc32 h] at kind
      contradiction
    split at hs
    · rename_i h
      cases hs
      rw [trunc8 h] at kind
      contradiction
    contradiction
  | ok p =>
    obtain ⟨n, f, s⟩ := p
    simp only [hs, meteredCount_eq] at he
    cases hc : readCount L s with
    | error a =>
      rw [hc] at he
      cases he
      exact ⟨n, f, s, hs, (readCount_limit kind).mp hc⟩
    | ok p =>
      obtain ⟨⟨lf, k, bits⟩, z⟩ := p
      simp only [hc] at he
      obtain ⟨_, _, _, _, err, _⟩ := readRefs_bound n k z
      cases hx : (meteredRefs n k z).out with
      | error a =>
        rw [hx] at he
        cases he
        rw [(err _ hx).1] at kind
        contradiction
      | ok p =>
        obtain ⟨xs, u⟩ := p
        simp only [hx] at he
        rcases end_error he with bad | bad <;> rw [bad] at kind <;> contradiction

end JBIG2.Resources
