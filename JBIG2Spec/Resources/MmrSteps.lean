import JBIG2.Mmr
import JBIG2Spec.Resources.Bitmap

/-!
# Packed MMR primitive costs (Plan §4 S3, T.88 6.2.6, T.6)

Count change-scan iterations, search comparisons, byte writes and attempted
code reads. Each unit follows one branch of the packed decoder. The search
is a linear scan with a hint, so its worst case per mode is the entire
change array. Code tables are fixed constants. Slow lookups additionally
charge each prefix test and each bit of the temporary window.
-/

namespace JBIG2.Resources
open Mmr

/-- Count visits to columns, including one visit per skipped byte. -/
def meteredChanges (bm : Bitmap) (y : Nat) :
    Nat → Nat → Bool → Array Nat → Array Nat × Nat
  | 0, _, _, acc => (acc, 0)
  | fuel + 1, x, col, acc =>
    if bm.width ≤ x then (acc, 0)
    else
      let r :=
        if x % 8 == 0 && x + 8 ≤ bm.width &&
            bm.rowByte y (x / 8) == (if col then (0xFF : UInt8) else 0) then
          meteredChanges bm y fuel (x + 8) col acc
        else
          let p := Bitmap.bitAt (bm.rowByte y (x / 8)) (x % 8)
          if p != col then meteredChanges bm y fuel (x + 1) p (acc.push x)
          else meteredChanges bm y fuel (x + 1) col acc
      (r.1, r.2 + 1)

private theorem changes_bound (bm : Bitmap) (y fuel x : Nat) (col : Bool) (acc : Array Nat) :
    let r := meteredChanges bm y fuel x col acc
    r.1 = changesFrom bm y fuel x col acc ∧
    r.1.size ≤ acc.size + r.2 ∧ r.2 ≤ bm.width - x := by
  induction fuel generalizing x col acc with
  | zero => simp [meteredChanges, changesFrom]
  | succ fuel ih =>
    simp only [meteredChanges, changesFrom]
    split
    · simp
    generalize (if col then (0xFF : UInt8) else 0) = mask
    split
    · obtain ⟨e, s, n⟩ := ih (x+8) col acc
      exact ⟨e, by simp only; omega, by omega⟩
    split
    · obtain ⟨e, s, n⟩ := ih (x+1) (Bitmap.bitAt (bm.rowByte y (x / 8)) (x % 8)) (acc.push x)
      rw [Array.size_push] at s
      exact ⟨e, by simp only; omega, by omega⟩
    · obtain ⟨e, s, n⟩ := ih (x+1) col acc
      exact ⟨e, by simp only; omega, by omega⟩

/-- Each stored change costs at least one visit. Each visit consumes a column or more. -/
theorem changesOf_bound (bm : Bitmap) (y : Nat) :
    let r := meteredChanges bm y (bm.width + 1) 0 false #[]
    r.1 = changesOf bm y ∧ (changesOf bm y).size ≤ r.2 ∧ r.2 ≤ bm.width := by
  obtain ⟨e, s, n⟩ := changes_bound bm y (bm.width + 1) 0 false #[]
  exact ⟨e, by simpa [e, changesOf] using s, by simpa using n⟩

/-- Count actual comparisons with array elements in the linear search. -/
def meteredSeek (C : Array Nat) (x : Nat) : Nat → Nat → Nat × Nat
  | 0, k => (k, 0)
  | fuel + 1, k =>
    if h : k < C.size then
      if C[k] ≤ x then
        let r := meteredSeek C x fuel (k + 1)
        (r.1, r.2 + 1)
      else (k, 1)
    else (k, 0)

private theorem seek_bound (C : Array Nat) (x fuel k : Nat) (hk : k ≤ C.size) :
    let r := meteredSeek C x fuel k
    r.1 = seekAbove C x fuel k ∧ r.1 ≤ C.size ∧ r.2 ≤ C.size - k := by
  induction fuel generalizing k with
  | zero => simp [meteredSeek, seekAbove, hk]
  | succ fuel ih =>
    simp only [meteredSeek, seekAbove]
    split
    · split
      · obtain ⟨e, s, n⟩ := ih (k+1) (by omega)
        exact ⟨e, s, by omega⟩
      · exact ⟨rfl, hk, by omega⟩
    · exact ⟨rfl, hk, Nat.zero_le _⟩

/-- Charge the hint comparison only when its index is in range. -/
def meteredFirst (C : Array Nat) (x hint : Nat) : Nat × Nat :=
  if h : 0 < hint ∧ hint ≤ C.size then
    let r := meteredSeek C x (C.size + 1) (if C[hint - 1] ≤ x then hint else 0)
    (r.1, r.2 + 1)
  else meteredSeek C x (C.size + 1) 0

/-- Bound the index and search work even for a stale hint or an unsorted array. -/
theorem firstAbove_bound (C : Array Nat) (x hint : Nat) :
    let r := meteredFirst C x hint
    r.1 = firstAbove C x hint ∧ firstAbove C x hint ≤ C.size ∧ r.2 ≤ C.size + 1 := by
  simp only [meteredFirst, firstAbove]
  split
  · rename_i h
    obtain ⟨e, s, n⟩ := seek_bound C x (C.size+1) (if C[hint-1] ≤ x then hint else 0)
      (by split <;> omega)
    exact ⟨e, e ▸ s, by omega⟩
  · obtain ⟨e, s, n⟩ := seek_bound C x (C.size+1) 0 (Nat.zero_le _)
    exact ⟨e, e ▸ s, by omega⟩

/-- Reference selection charges the search only on a real column.
Two additional constant-time getD operations suffice after this search. -/
def meteredRef (C : Array Nat) (w a0 : Nat) (start black : Bool) (hint : Nat) :
    (Nat × Nat × Nat) × Nat :=
  let search := if start then (0, 0) else meteredFirst C a0 hint
  let k := search.1
  let k1 := if k < C.size && ((k % 2 == 0) == black) then k + 1 else k
  let b1 := C.getD k1 w
  let b2 := if k1 < C.size then C.getD (k1 + 1) w else b1
  ((b1, b2, k), search.2)

/-- The search cost and returned hint are bounded by the reference width
when the array is produced by changesOf. -/
theorem refB1B2_bound (C : Array Nat) (w a0 : Nat) (start black : Bool) (hint : Nat)
    (hC : C.size ≤ w) :
    let r := meteredRef C w a0 start black hint
    r.1 = refB1B2 C w a0 start black hint ∧ r.2 ≤ w + 1 ∧ r.1.2.2 ≤ w := by
  obtain ⟨e, k, n⟩ := firstAbove_bound C a0 hint
  cases start
  · simp only [meteredRef, refB1B2, Bool.false_eq_true, ↓reduceIte, e]
    exact ⟨trivial, by omega, by omega⟩
  · simp [meteredRef, refB1B2]

private def meteredFill (bm : Bitmap) (y : Nat) : Nat → Nat → Bitmap × Nat
  | _, 0 => (bm, 0)
  | c, n+1 =>
    let r := meteredFill (bm.setByte y c 0xFF) y (c+1) n
    (r.1, r.2 + 1)

private theorem fill_bound (bm : Bitmap) (y c n : Nat) :
    meteredFill bm y c n = (fillBytes bm y c n, n) ∧
    (fillBytes bm y c n).width = bm.width ∧ (fillBytes bm y c n).height = bm.height := by
  induction n generalizing bm c with
  | zero => simp [meteredFill, fillBytes]
  | succ n ih =>
    obtain ⟨e, w, h⟩ := ih (bm.setByte y c 0xFF) (c+1)
    simp [meteredFill, fillBytes, e, w, h]

/-- Count calls to setByte, including masked writes to the first and last bytes. -/
def meteredPaint (bm : Bitmap) (y x0 x1 : Nat) : Bitmap × Nat :=
  let x1 := min x1 bm.width
  if x1 ≤ x0 then (bm, 0)
  else
    let c0 := x0 / 8
    let c1 := (x1 - 1) / 8
    let m0 : UInt8 := (0xFF : UInt8) >>> (x0 % 8).toUInt8
    let m1 : UInt8 := ((0xFF00 : UInt16) >>> ((x1 - 1) % 8 + 1).toUInt16).toUInt8
    if c0 == c1 then (orByte bm y c0 (m0 &&& m1), 1)
    else
      let r := meteredFill (orByte bm y c0 m0) y (c0 + 1) (c1 - c0 - 1)
      (orByte r.1 y c1 m1, r.2 + 2)

/-- A paint keeps both dimensions and writes at most one packed row. -/
theorem paint_bound (bm : Bitmap) (y x0 x1 : Nat) :
    let r := meteredPaint bm y x0 x1
    r.1 = paint bm y x0 x1 ∧ r.2 ≤ Bitmap.strideOf bm.width ∧
    (paint bm y x0 x1).width = bm.width ∧ (paint bm y x0 x1).height = bm.height := by
  simp only [meteredPaint, paint, Bitmap.strideOf]
  split
  · simp
  split
  · simp only [orByte, Bitmap.width_setByte, Bitmap.height_setByte, true_and, and_true]
    omega
  · rename_i h
    simp only [beq_iff_eq] at h
    simp only [orByte, (fill_bound _ _ _ _).1, (fill_bound _ _ _ _).2.1,
      (fill_bound _ _ _ _).2.2, Bitmap.width_setByte, Bitmap.height_setByte, true_and, and_true]
    omega

/-! ## The two slow-path prefix scans -/

private def scan {α β : Type} (f : α → Option β) : List α → Option β × Nat
  | [] => (none, 0)
  | e :: es =>
    match f e with
    | some v => (some v, 1)
    | none =>
      let r := scan f es
      (r.1, r.2 + 1)

private theorem scan_bound {α β : Type} (f : α → Option β) (xs : List α) :
    (scan f xs).1 = xs.findSome? f ∧ (scan f xs).2 ≤ xs.length ∧
      ∀ v, (scan f xs).1 = some v → ∃ e ∈ xs, f e = some v := by
  induction xs with
  | nil => simp [scan]
  | cons e es ih =>
    cases he : f e with
    | some v =>
      simp only [scan, he, List.findSome?, List.length_cons]
      exact ⟨trivial, by omega, fun _ hv => ⟨e, by simp, he.trans hv⟩⟩
    | none =>
      simp only [scan, he, List.findSome?, List.length_cons]
      refine ⟨ih.1, Nat.succ_le_succ ih.2.1, ?_⟩
      intro v hv
      obtain ⟨x, h, hx⟩ := ih.2.2 v hv
      exact ⟨x, List.mem_cons_of_mem _ h, hx⟩

private theorem scan_any {α : Type} (p : α → Bool) (xs : List α) :
    (scan (fun x => if p x then some () else none) xs).1.isSome = xs.any p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [scan, h, ih]

private def meteredSlow {α : Type} (t : CodeTable α) (kind : Nat) (b : BitReader) :
    Except Error (α × BitReader) × Nat :=
  let bits := nextBits b (min t.width b.bitsLeft)
  let found := scan (fun e => if e.1 <+: bits then some (e.2, e.1.length) else none) t.codes
  let nTests := bits.length + found.2
  match found.1 with
  | some (v, n) =>
    if h : b.bpos + n ≤ 8 * b.stop then (.ok (v, advance b n h), nTests)
    else (.error (Error.truncated .mmr (b.bpos / 8)), nTests)
  | none =>
    let more := scan (fun e => if bits <+: e.1 then some () else none) t.codes
    let cost := nTests + more.2
    if more.1.isSome then (.error (Error.truncated .mmr (b.bpos / 8)), cost)
    else (.error (Error.malformed .mmr (b.bpos / 8) (a := kind)), cost)

/-- Charge one fixed four-byte probe, then the slow window and prefix scans if needed. -/
def meteredCode {α : Type} (t : CodeTable α) (kind : Nat) (b : BitReader) :
    Except Error (α × BitReader) × Nat :=
  let i := peekPad b t.width
  let slow := fun _ : Unit =>
    let r := meteredSlow t kind b
    (r.1, r.2 + 1)
  if hi : i < t.entries.size then
    match t.entries[i] with
    | some (v, n) =>
      if h : b.bpos + n ≤ 8 * b.stop then (.ok (v, advance b n h), 1) else slow ()
    | none => slow ()
  else slow ()

/-- Success identifies a real code, decreasing the remaining input by its length. -/
def CodeStep {α : Type} (t : CodeTable α) (b : BitReader)
    (r : Except Error (α × BitReader)) : Prop :=
  ∀ v b', r = .ok (v, b') → ∃ bits, (bits, v) ∈ t.codes ∧
    b'.bitsLeft + bits.length = b.bitsLeft ∧ b'.stop = b.stop ∧ b'.data = b.data

private theorem advance_step {α : Type} {t : CodeTable α} {b : BitReader} {n : Nat}
    {bits : List Bool} {v : α} (hm : (bits, v) ∈ t.codes) (hn : bits.length = n)
    (h : b.bpos + n ≤ 8 * b.stop) : CodeStep t b (.ok (v, advance b n h)) := by
  intro a b' he
  cases he
  refine ⟨bits, hm, ?_, rfl, rfl⟩
  simp only [BitReader.bitsLeft, advance]
  omega

private theorem slow_bound {α : Type} (t : CodeTable α) (kind : Nat) (b : BitReader) :
    let r := meteredSlow t kind b
    r.1 = slowCode t kind b ∧ r.2 ≤ t.width + 2 * t.codes.length ∧ CodeStep t b r.1 := by
  let bits := nextBits b (min t.width b.bitsLeft)
  let f := fun e : List Bool × α => if e.1 <+: bits then some (e.2, e.1.length) else none
  let p := fun e : List Bool × α => decide (bits <+: e.1)
  let g := fun e => if p e then some () else none
  have len : bits.length ≤ t.width := by simp [bits, nextBits]; omega
  obtain ⟨eq, le, mem⟩ := scan_bound f t.codes
  have more := (scan_bound g t.codes).2.1
  have any : (scan g t.codes).1.isSome = t.codes.any p := scan_any p _
  simp only [meteredSlow, slowCode, CodeTable.find?]
  simp only [g, p, f, bits, decide_eq_true_eq] at len eq le mem more any
  rw [← eq]
  cases he : (scan f t.codes).1 with
  | none =>
    simp only
    rw [any]
    split <;> exact ⟨rfl, by simp only; omega, by simp [CodeStep]⟩
  | some v =>
    simp only [f, bits] at he
    simp only
    obtain ⟨⟨c, a⟩, hm, hv⟩ := mem v he
    split at hv
    · cases hv
      split
      · exact ⟨rfl, by simp only; omega, advance_step hm rfl _⟩
      · exact ⟨rfl, by simp only; omega, by simp [CodeStep]⟩
    · contradiction

/-- Code reads, including truncated and malformed codes, cost at most one
probe, one bounded window and two passes over the codes. -/
theorem readCode_bound {α : Type} (t : CodeTable α) (kind : Nat) (b : BitReader) :
    let r := meteredCode t kind b
    r.1 = readCode t kind b ∧ r.2 ≤ t.width + 2 * t.codes.length + 1 ∧
    CodeStep t b (readCode t kind b) := by
  obtain ⟨e, le, step⟩ := slow_bound t kind b
  rw [e] at step
  simp only [meteredCode, readCode]
  split
  · rename_i hi
    cases hv : t.entries[peekPad b t.width] with
    | some pair =>
      obtain ⟨v, n⟩ := pair
      simp only
      split
      · obtain ⟨_, c, hc, hn, _⟩ := t.entries_ok _ hi v n hv
        exact ⟨rfl, Nat.succ_le_succ (Nat.zero_le _), advance_step hc hn _⟩
      · exact ⟨e, Nat.succ_le_succ le, step⟩
    | none => exact ⟨e, Nat.succ_le_succ le, step⟩
  · exact ⟨e, Nat.succ_le_succ le, step⟩

/-- Interface for row induction with the mode table abstracted to prevent
kernel reduction of its 4096 entries. -/
def ModeBudget (t : CodeTable Spec.Mmr.Mode) : Prop :=
  ∀ b : BitReader,
    let r := meteredCode t 1 b
    r.1 = readCode t 1 b ∧ r.2 ≤ 222 ∧
    ∀ m b', readCode t 1 b = .ok (m, b') →
      b'.bitsLeft < b.bitsLeft ∧ b'.stop = b.stop ∧ b'.data = b.data

/-- The mode table satisfies the same work budget as a run table, with
at most 12 bits per prefix and at least one consumed bit per success. -/
theorem mode_bound : ModeBudget modeTable := by
  intro b
  obtain ⟨e, n, step⟩ := readCode_bound modeTable 1 b
  refine ⟨e, Nat.le_trans n (by decide), ?_⟩
  intro m b' he
  obtain ⟨c, hc, hlen, h⟩ := step m b' he
  have hcode := List.all_eq_true.mp Spec.Mmr.code_lengths.1 (c, m) hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcode
  exact ⟨by omega, h⟩

private theorem values (black : Bool) :
    ((Spec.Mmr.runCodes black).all fun e => decide (e.2 ≤ 2560)) = true := by
  cases black <;> decide +kernel

/-- A run code probes up to 13 bits and scans at most 104 codes twice.
Each success consumes at least two bits and adds at most 2560 pixels. -/
theorem runCode_bound (black : Bool) (b : BitReader) :
    let r := meteredCode (runTable black) 2 b
    r.1 = readCode (runTable black) 2 b ∧ r.2 ≤ 222 ∧
    ∀ v b', readCode (runTable black) 2 b = .ok (v, b') →
      b'.bitsLeft + 2 ≤ b.bitsLeft ∧ v ≤ 2560 ∧ b'.stop = b.stop ∧ b'.data = b.data := by
  obtain ⟨e, n, step⟩ := readCode_bound (runTable black) 2 b
  refine ⟨e, Nat.le_trans n (by cases black <;> decide), ?_⟩
  intro v b' he
  obtain ⟨c, hc, hlen, h⟩ := step v b' he
  rw [runTable_codes] at hc
  have hv := List.all_eq_true.mp (values black) (c, v) hc
  have lengths : ((Spec.Mmr.runCodes black).all fun e =>
      2 ≤ e.1.length && e.1.length ≤ 13) = true := by
    cases black
    · exact Spec.Mmr.code_lengths.2.1
    · exact Spec.Mmr.code_lengths.2.2
  have hcode := List.all_eq_true.mp lengths (c, v) hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcode hv
  exact ⟨by omega, hv, h⟩

/-- Run decoding with the number of attempted codes and their combined cost.
An exhausted fuel counter dispatches once without reading another code. -/
def meteredRun (black : Bool) :
    Nat → BitReader → Nat → Except Error (Nat × BitReader) × Nat × Nat
  | 0, b, _ => (.error (Error.malformed .mmr (b.bpos / 8) (a := 5)), 0, 0)
  | fuel + 1, b, acc =>
    let c := meteredCode (runTable black) 2 b
    match c.1 with
    | .error e => (.error e, 1, c.2)
    | .ok (v, b') =>
      if v < 64 then (.ok (acc + v, b'), 1, c.2)
      else
        let r := meteredRun black fuel b' (acc + v)
        (r.1, r.2.1 + 1, c.2 + r.2.2)

/-- A run pays for all but possibly its last attempt from consumed bits.
Successful runs pay for every attempt and keep the same input buffer. -/
theorem readRun_bound (black : Bool) (fuel : Nat) (b : BitReader) (acc : Nat) :
    let r := meteredRun black fuel b acc
    r.1 = readRun black fuel b acc ∧
    r.2.1 ≤ fuel ∧ 2 * r.2.1 ≤ b.bitsLeft + 2 ∧ r.2.2 ≤ 222 * r.2.1 ∧
    ∀ v b', readRun black fuel b acc = .ok (v, b') →
      0 < r.2.1 ∧ b'.bitsLeft + 2 * r.2.1 ≤ b.bitsLeft ∧
      v ≤ acc + 2560 * r.2.1 ∧ b'.stop = b.stop ∧ b'.data = b.data := by
  induction fuel generalizing b acc with
  | zero => simp [meteredRun, readRun]
  | succ fuel ih =>
    obtain ⟨eq, cost, step⟩ := runCode_bound black b
    simp only [meteredRun, readRun, eq]
    cases he : readCode (runTable black) 2 b with
    | error e => simp [cost]
    | ok pair =>
      obtain ⟨v, b'⟩ := pair
      obtain ⟨left, val, stop, data⟩ := step v b' he
      simp only
      split <;> simp only
      · refine ⟨trivial, by omega, by omega, cost, ?_⟩
        intro z bz hz
        cases hz
        exact ⟨by decide, left, by omega, stop, data⟩
      · obtain ⟨e, n, lim, c, succ⟩ := ih b' (acc + v)
        refine ⟨e, by omega, by omega, by omega, ?_⟩
        intro z bz hz
        obtain ⟨_, left', val', stop', data'⟩ := succ z bz hz
        exact ⟨by omega, by omega, by omega, stop'.trans stop, data'.trans data⟩

/-- Bound run work directly by the number of input bytes, on errors too. -/
theorem run_input_bound (black : Bool) (b : BitReader) :
    let r := meteredRun black (b.bitsLeft + 1) b 0
    r.2.1 ≤ 4 * b.data.size + 1 ∧ r.2.2 ≤ 222 * (4 * b.data.size + 1) := by
  obtain ⟨_, _, lim, c, _⟩ := readRun_bound black (b.bitsLeft + 1) b 0
  have := b.stop_le
  simp only [BitReader.bitsLeft] at lim c ⊢
  constructor <;> omega

end JBIG2.Resources
