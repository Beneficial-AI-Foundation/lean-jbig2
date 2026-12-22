import JBIG2Spec.Resources.MmrSteps
import JBIG2Spec.MmrEquiv

/-!
# MMR row and region resources (Plan §4 S3, T.88 6.2.6 and 7.2.7, T.6)

A unit is a primitive from MmrSteps (probe, window bit, prefix test, search
comparison, byte write or scan visit), a row or mode dispatch, a run dispatch,
or a fixed-size guard or marker operation. Charge one unit for each packed
byte initialized. The proof keeps a credit for unread bits on success, so
successive runs, modes and rows share a single input budget. On error no
credit is required. Logical buffer sizes exclude runtime capacity and headers.
-/

namespace JBIG2.Resources
open Mmr Spec.MmrEquiv

/-- Paid in advance for each bit. One mode can scan the change list and
paint a row. Horizontal runs pay separately from the bits they consume. -/
def mmrCredit (w : Nat) (b : BitReader) : Nat := (500 + 2 * w) * b.bitsLeft

/-- A row or sequence of rows paired with work already performed. -/
abbrev MmrTrace := Except Error (Bitmap × BitReader) × Nat

private def addCost (k : Nat) (r : MmrTrace) : MmrTrace := (r.1, k + r.2)

/-- Exact outcome, work budget and the bitmap dimensions for the next step.
Successful results reserve credit for all remaining bits. -/
def MmrBound (w h budget : Nat) (r : MmrTrace) (result : Except Error (Bitmap × BitReader)) :
    Prop :=
  r.1 = result ∧ r.2 ≤ budget ∧
  ∀ bm b, result = .ok (bm, b) →
    bm.width = w ∧ bm.height = h ∧ r.2 + mmrCredit w b ≤ budget

private theorem MmrBound.charge {w h n m k : Nat} {r : MmrTrace}
    {result : Except Error (Bitmap × BitReader)} (a : MmrBound w h n r result)
    (le : k + n ≤ m) : MmrBound w h m (addCost k r) result := by
  obtain ⟨eq, bound, ok⟩ := a
  simp only [MmrBound, addCost, eq]
  refine ⟨trivial, by omega, ?_⟩
  intro bm b he
  obtain ⟨hw, hh, c⟩ := ok bm b he
  exact ⟨hw, hh, by omega⟩

private theorem failed {w h m k : Nat} {e : Error} (le : k ≤ m) :
    MmrBound w h m (.error e, k) (.error e) :=
  ⟨rfl, le, by simp⟩

private theorem done {bm : Bitmap} {b : BitReader} {w h m k : Nat} (hw : bm.width = w)
    (hh : bm.height = h) (le : k + mmrCredit w b ≤ m) :
    MmrBound w h m (.ok (bm, b), k) (.ok (bm, b)) := by
  refine ⟨rfl, Nat.le_trans (Nat.le_add_right _ _) le, ?_⟩
  intro a z he
  cases he
  exact ⟨hw, hh, le⟩

private def runCost (black : Bool) (b : BitReader) : Nat :=
  let r := meteredRun black (b.bitsLeft + 1) b 0
  r.2.2 + r.2.1 + 1

private theorem run_cost (w : Nat) (black : Bool) (b : BitReader) :
    runCost black b ≤ mmrCredit w b + 224 ∧
    ∀ v z, readRun black (b.bitsLeft + 1) b 0 = .ok (v, z) →
      runCost black b + mmrCredit w z ≤ mmrCredit w b := by
  obtain ⟨_, _, lim, c, ok⟩ := readRun_bound black (b.bitsLeft+1) b 0
  simp only [runCost, mmrCredit, Nat.add_mul]
  refine ⟨by omega, ?_⟩
  intro v z he
  obtain ⟨pos, le, _⟩ := ok v z he
  have := Nat.mul_le_mul_left (2*w) (show z.bitsLeft ≤ b.bitsLeft by omega)
  omega

private theorem mode_cost (w : Nat) {b z : BitReader} (le : z.bitsLeft < b.bitsLeft) :
    mmrCredit w z + (500 + 2*w) ≤ mmrCredit w b := by
  unfold mmrCredit
  rw [← Nat.mul_succ]
  exact Nat.mul_le_mul_left _ le

private def ink (bm : Bitmap) (y a z : Nat) := (meteredPaint bm y a z).2

private theorem ink_bound {bm : Bitmap} {w h : Nat} (hw : bm.width = w) (hh : bm.height = h)
    (y a z : Nat) :
    ink bm y a z ≤ w ∧ (paint bm y a z).width = w ∧ (paint bm y a z).height = h := by
  obtain ⟨_, cost, ew, eh⟩ := paint_bound bm y a z
  unfold Bitmap.strideOf at cost
  exact ⟨Nat.le_trans cost (by omega), ew.trans hw, eh.trans hh⟩

/-- Meter the actual control flow of a row using the C7 parameter for the mode table.
The auxiliary metered primitives provide costs. Results use the packed operations. -/
def meteredMmrRow (T : CodeTable Spec.Mmr.Mode) (w y : Nat) (C : Array Nat) :
    Nat → Bitmap → BitReader → Nat → Bool → Bool → Nat → MmrTrace
  | 0, _, b, _, _, _, _ => (.error (Error.malformed .mmr (b.bpos / 8) (a := 5)), 1)
  | fuel + 1, bm, b, a0, start, black, hint =>
    if !start && w ≤ a0 then (.ok (bm, b), 1)
    else
      let cost := (meteredCode T 1 b).2 + 1
      match readCode T 1 b with
      | .error e => (.error e, cost)
      | .ok (m, b') =>
        match m with
        | .pass =>
          let (_, p, k) := refB1B2 C w a0 start black hint
          let n := cost + (meteredRef C w a0 start black hint).2
          if !start && black then
            addCost (n + ink bm y a0 p)
              (meteredMmrRow T w y C fuel (paint bm y a0 p) b' (max p a0) false true k)
          else addCost n (meteredMmrRow T w y C fuel bm b' p false black k)
        | .vertical d =>
          let (q, _, k) := refB1B2 C w a0 start black hint
          let n := cost + (meteredRef C w a0 start black hint).2
          let a1 := Spec.Mmr.vTarget w q d
          if !start && black then
            addCost (n + ink bm y a0 a1)
              (meteredMmrRow T w y C fuel (paint bm y a0 a1) b' (max a1 a0) false false k)
          else addCost n (meteredMmrRow T w y C fuel bm b' a1 false (!black) k)
        | .horizontal =>
          let n := cost + runCost black b'
          match readRun black (b'.bitsLeft + 1) b' 0 with
          | .error e => (.error e, n)
          | .ok (r1, b1) =>
            let n := n + runCost (!black) b1
            match readRun (!black) (b1.bitsLeft + 1) b1 0 with
            | .error e => (.error e, n)
            | .ok (r2, b2) =>
              let x0 := if start then 0 else a0
              let x1 := min (x0 + r1) w
              let x2 := min (x1 + r2) w
              let lo := if black then x0 else x1
              let hi := if black then x1 else x2
              addCost (n + ink bm y lo hi)
                (meteredMmrRow T w y C fuel (paint bm y lo hi) b2 x2 false black hint)
        | .extension _ => (.error (Error.malformed .mmr (b.bpos / 8) (a := 3)), cost)
        | .eol => (.error (Error.malformed .mmr (b.bpos / 8) (a := 4)), cost)

private theorem row_bound (T : CodeTable Spec.Mmr.Mode) (ht : ModeBudget T)
    (w h y : Nat) (C : Array Nat) (hc : C.size ≤ w) (fuel : Nat) (bm : Bitmap) (b : BitReader)
    (a0 : Nat) (start black : Bool) (hint : Nat) (hw : bm.width = w) (hh : bm.height = h) :
    MmrBound w h (mmrCredit w b + 224)
      (meteredMmrRow T w y C fuel bm b a0 start black hint)
      (decodeRowT T w y C fuel bm b a0 start black hint) := by
  induction fuel generalizing bm b a0 start black hint with
  | zero =>
    simp only [meteredMmrRow, decodeRowT]
    exact failed (by omega)
  | succ fuel ih =>
    simp only [meteredMmrRow, decodeRowT]
    split
    · exact done hw hh (by omega)
    obtain ⟨_, cost, progress⟩ := ht b
    cases he : readCode T 1 b with
    | error e => exact failed (by omega)
    | ok pair =>
      obtain ⟨m, z⟩ := pair
      have pay := mode_cost w (progress m z he).1
      have search := (refB1B2_bound C w a0 start black hint hc).2.1
      generalize refB1B2 C w a0 start black hint = ref
      obtain ⟨q, p, k⟩ := ref
      cases m with
      | extension _ => exact failed (by omega)
      | eol => exact failed (by omega)
      | pass =>
        simp only
        split
        · obtain ⟨c, ew, eh⟩ := ink_bound hw hh y a0 p
          exact (ih _ z _ _ _ _ ew eh).charge (by omega)
        · exact (ih bm z _ _ _ _ hw hh).charge (by omega)
      | vertical d =>
        simp only
        split
        · obtain ⟨c, ew, eh⟩ := ink_bound hw hh y a0 (Spec.Mmr.vTarget w q d)
          exact (ih _ z _ _ _ _ ew eh).charge (by omega)
        · exact (ih bm z _ _ _ _ hw hh).charge (by omega)
      | horizontal =>
        simp only
        obtain ⟨bound₁, ok₁⟩ := run_cost w black z
        cases he₁ : readRun black (z.bitsLeft+1) z 0 with
        | error e => exact failed (by omega)
        | ok pair =>
          obtain ⟨v₁, z₁⟩ := pair
          have pay₁ := ok₁ v₁ z₁ he₁
          simp only
          obtain ⟨bound₂, ok₂⟩ := run_cost w (!black) z₁
          cases he₂ : readRun (!black) (z₁.bitsLeft+1) z₁ 0 with
          | error e => exact failed (by omega)
          | ok pair =>
            obtain ⟨v₂, z₂⟩ := pair
            have pay₂ := ok₂ v₂ z₂ he₂
            simp only
            generalize (if start then 0 else a0) = x0
            generalize min (x0 + v₁) w = x1
            generalize min (x1 + v₂) w = x2
            cases black <;> simp only [Bool.false_eq_true, ↓reduceIte]
            · obtain ⟨c, ew, eh⟩ := ink_bound hw hh y x1 x2
              exact (ih _ z₂ _ _ _ _ ew eh).charge (by omega)
            · obtain ⟨c, ew, eh⟩ := ink_bound hw hh y x0 x1
              exact (ih _ z₂ _ _ _ _ ew eh).charge (by omega)

/-- The concrete packed row decoder for arbitrary initial state and fuel,
including zero fuel, extension, EOL and either failed horizontal run. -/
theorem mmr_row_bound (w y : Nat) (C : Array Nat) (hc : C.size ≤ w) (fuel : Nat)
    (bm : Bitmap) (b : BitReader) (a0 : Nat) (start black : Bool) (hint : Nat)
    (hw : bm.width = w) :
    MmrBound w bm.height (mmrCredit w b + 224)
      (meteredMmrRow modeTable w y C fuel bm b a0 start black hint)
      (decodeRow w y C fuel bm b a0 start black hint) := by
  rw [decodeRow_eq]
  exact row_bound _ mode_bound _ _ _ _ hc _ _ _ _ _ _ _ hw rfl

/-- Count row dispatches and changes only when the next row actually needs them. -/
def meteredMmrRows (T : CodeTable Spec.Mmr.Mode) (w : Nat) :
    Nat → Nat → Bitmap → Array Nat → BitReader → MmrTrace
  | 0, _, bm, _, b => (.ok (bm, b), 1)
  | n+1, y, bm, C, b =>
    let r := meteredMmrRow T w y C (b.bitsLeft+1) bm b 0 true false 0
    match r.1 with
    | .error e => (.error e, 1 + r.2)
    | .ok (bm', b') =>
      match n with
      | 0 => (.ok (bm', b'), 1 + r.2)
      | n+1 =>
        let changes := meteredChanges bm' y (bm'.width + 1) 0 false #[]
        addCost (1 + r.2 + changes.2)
          (meteredMmrRows T w (n+1) (y+1) bm' (changesOf bm' y) b')

private theorem rows_step (R : RowDec) (w n y : Nat) (bm : Bitmap) (C : Array Nat)
    (b : BitReader) :
    decodeRowsF R w (n + 1) y bm C b =
      match R w y C (b.bitsLeft + 1) bm b 0 true false 0 with
      | .error e => .error e
      | .ok (bm, b) =>
        match n with
        | 0 => .ok (bm, b)
        | n + 1 => decodeRowsF R w (n + 1) (y + 1) bm (changesOf bm y) b := by
  cases n <;> rfl

private theorem rows_bound (T : CodeTable Spec.Mmr.Mode) (ht : ModeBudget T)
    (w h n y : Nat) (bm : Bitmap) (C : Array Nat) (b : BitReader)
    (hw : bm.width = w) (hh : bm.height = h) (hc : C.size ≤ w) :
    MmrBound w h (mmrCredit w b + n * (w+225) + 1) (meteredMmrRows T w n y bm C b)
      (decodeRowsF (decodeRowT T) w n y bm C b) := by
  induction n generalizing y bm C b with
  | zero =>
    rw [meteredMmrRows, Nat.zero_mul]
    exact done hw hh (by omega)
  | succ n ih =>
    rw [meteredMmrRows, rows_step, Nat.succ_mul]
    obtain ⟨eq, cost, ok⟩ := row_bound T ht w h y C hc (b.bitsLeft+1) bm b 0 true false 0 hw hh
    simp only [eq]
    cases he : decodeRowT T w y C (b.bitsLeft+1) bm b 0 true false 0 with
    | error e => exact failed (by omega)
    | ok pair =>
      obtain ⟨p, z⟩ := pair
      obtain ⟨ew, eh, pay⟩ := ok p z he
      cases n with
      | zero =>
        simp only [Nat.zero_mul]
        exact done ew eh (by omega)
      | succ n =>
        obtain ⟨_, size, scan⟩ := changesOf_bound p y
        have small : (changesOf p y).size ≤ w := by omega
        exact (ih (y+1) p _ z ew eh small).charge (by omega)

/-- Actual region row loop, including work before an error and every
reference scan. All change arrays are bounded by the checked width. -/
theorem mmr_rows_bound (w n y : Nat) (bm : Bitmap) (C : Array Nat) (b : BitReader)
    (hw : bm.width = w) (hc : C.size ≤ w) :
    MmrBound w bm.height (mmrCredit w b + n * (w+225) + 1)
      (meteredMmrRows modeTable w n y bm C b) (decodeRows w n y bm C b) := by
  rw [decodeRows_eq]
  exact rows_bound _ mode_bound _ _ _ _ _ _ _ hw rfl hc

/-- Uniform work bound in the declared limits and the available input bytes.
The area term accounts for scans of the previous row, the other height
term for dispatch and final code attempts. -/
def mmrWork (L : Limits) (bytes : Nat) : Nat :=
  maxPacked L + (500 + 2 * L.maxPageSide) * (8 * bytes) +
    L.maxPageArea + 225 * L.maxPageSide + 3

private def finishMmr (required : Bool) (stage : Stage) (bm : Bitmap) (b : BitReader) :
    Except Error (Bitmap × Reader) :=
  if required then
    if hlen : b.bpos + 24 ≤ 8 * b.stop then
      if peekPad b 24 == 0x001001 then .ok (bm, (advance b 24 hlen).toReader stage)
      else .error (Error.malformed .mmr (b.bpos / 8) (a := 6))
    else .error (Error.truncated .mmr (b.bpos / 8))
  else .ok (bm, (skipEofb b).toReader stage)

/-- The policy chooses required or optional EOFB. The guard always runs.
Charge allocation only for checked dimensions and marker handling only
after every row has succeeded. -/
def meteredMmr (required : Bool) (L : Limits) (w h : Nat) (r : Reader) :
    Except Error (Bitmap × Reader) × Nat :=
  match checkBitmapSize L w h .mmr r.pos with
  | .error e => (.error e, 1)
  | .ok () =>
    let rows := meteredMmrRows modeTable w h 0 (Bitmap.alloc w h false) #[]
      (BitReader.ofReader r .mmr)
    let cost := 1 + packed w h + rows.2
    match rows.1 with
    | .error e => (.error e, cost)
    | .ok (bm, b) => (finishMmr required r.stage bm b, cost + 1)

/-- Exact actual result for either policy, including a missing or wrong EOFB. -/
theorem meteredMmr_eq (required : Bool) (L : Limits) (w h : Nat) (r : Reader) :
    (meteredMmr required L w h r).1 =
      (if required then decodeTerminated else decode) L w h r := by
  have eq := (mmr_rows_bound w h 0 (Bitmap.alloc w h false) #[]
    (BitReader.ofReader r .mmr) rfl (Nat.zero_le _)).1
  cases required <;>
    simp only [meteredMmr, Bool.false_eq_true, ↓reduceIte, decodeTerminated, decode, eq] <;>
    cases checkBitmapSize L w h .mmr r.pos with
    | error e => rfl
    | ok u =>
      cases u
      cases decodeRows w h 0 (Bitmap.alloc w h false) #[] (BitReader.ofReader r .mmr) with
      | error e => rfl
      | ok p => cases p; rfl

private theorem work_dim {L : Limits} {w h : Nat} (d : Dims L w h) (r : Reader) :
    1 + packed w h + (mmrCredit w (BitReader.ofReader r .mmr) + h * (w+225) + 1) + 1 ≤
      mmrWork L r.remaining := by
  have left : (BitReader.ofReader r .mmr).bitsLeft = 8 * r.remaining := by
    simp only [BitReader.bitsLeft, BitReader.ofReader, Reader.remaining, Nat.mul_sub]
  have credit := Nat.mul_le_mul_right (8 * r.remaining)
    (show 500 + 2*w ≤ 500 + 2*L.maxPageSide by have := d.1; omega)
  have bytes := d.bytes
  obtain ⟨_, hh, ha⟩ := d
  unfold mmrCredit mmrWork
  rw [left, Nat.mul_add h w, Nat.mul_comm h w]
  omega

/-- Size failure stops before the row loop, with the exact first limit diagnostic. -/
theorem mmr_oversize {L : Limits} {w h : Nat} {r : Reader} {e : Error}
    (required : Bool) (failure : SizeFailure L w h .mmr r.pos e) :
    (if required then decodeTerminated else decode) L w h r = .error e ∧
      (meteredMmr required L w h r).2 = 1 := by
  rw [← meteredMmr_eq, meteredMmr, check_size_error_iff.mpr failure]
  exact ⟨rfl, rfl⟩

/-- Work on every path and exact dimensions and packed allocation on success.
The input length is the remaining slice, even for a subreader. -/
theorem mmr_bound (required : Bool) (L : Limits) (w h : Nat) (r : Reader) :
    (meteredMmr required L w h r).2 ≤ mmrWork L r.remaining ∧
    ∀ bm z, (if required then decodeTerminated else decode) L w h r = .ok (bm, z) →
      bm.width = w ∧ bm.height = h ∧ Fits L bm ∧ bm.data.size ≤ maxPacked L := by
  rw [← meteredMmr_eq, meteredMmr]
  cases he : checkBitmapSize L w h .mmr r.pos with
  | error e =>
    simp only
    refine ⟨by unfold mmrWork; omega, by simp⟩
  | ok u =>
    cases u
    have d := check_ok.mp he
    have work := work_dim d r
    obtain ⟨eq, cost, ok⟩ := mmr_rows_bound w h 0 (Bitmap.alloc w h false) #[]
      (BitReader.ofReader r .mmr) rfl (Nat.zero_le _)
    simp only [eq]
    cases rows : decodeRows w h 0 (Bitmap.alloc w h false) #[] (BitReader.ofReader r .mmr) with
    | error e =>
      simp only
      exact ⟨by omega, by simp⟩
    | ok pair =>
      obtain ⟨p, b⟩ := pair
      obtain ⟨hw, hh, _⟩ := ok p b rows
      have f : Fits L p := by rw [Fits, hw, hh]; exact d
      simp only
      refine ⟨by omega, ?_⟩
      intro bm z hz
      unfold finishMmr at hz
      split at hz
      · split at hz
        · split at hz
          · cases hz; exact ⟨hw, hh, f, f.bytes⟩
          · contradiction
        · contradiction
      · cases hz; exact ⟨hw, hh, f, f.bytes⟩

/-- A caller using segment-specific limits can charge a subreader to the
enclosing input even if previous stages have consumed part of the slice. -/
theorem mmr_segment_work (required : Bool) (L : Limits) (segmentBytes w h : Nat)
    (r : Reader) {bytes : Nat} (le : r.remaining ≤ bytes) :
    (meteredMmr required (L.forSegment segmentBytes) w h r).2 ≤ mmrWork L bytes := by
  apply Nat.le_trans (mmr_bound required (L.forSegment segmentBytes) w h r).1
  change mmrWork L r.remaining ≤ mmrWork L bytes
  have := Nat.mul_le_mul_left (500 + 2 * L.maxPageSide) (Nat.mul_le_mul_left 8 le)
  unfold mmrWork
  omega

end JBIG2.Resources
