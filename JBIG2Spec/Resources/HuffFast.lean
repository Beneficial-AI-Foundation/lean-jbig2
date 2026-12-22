import JBIG2Spec.Resources.HuffAssign

/-!
# Huffman lookup resources (Plan §4 S3, T.88 B.3–4)

Construction counts initialized slots, table and code-list visits, and slot
updates. Decoding counts lookup, padded lookahead bits, fallback comparisons,
skip and value dispatch, and attempted range-bit reads including truncation.
The bounds cover logical storage and iterations. They do not assume a
particular runtime representation for arrays or unbounded integers.
-/

namespace JBIG2.Resources

open Spec.Huffman
open Huffman

/-- Shape sufficient for the resource bounds, even without prefix freedom.
The width field is explicit because arbitrary FastTable records can exceed
the width chosen by `ofCoded`. -/
structure FastBound (ft : FastTable) (N P R : Nat) : Prop where
  /-- At most N lines have a code. -/
  count : ft.codes.length ≤ N
  /-- Every prefix and value length fits. -/
  fields : ∀ e ∈ ft.codes, e.2.length ≤ P ∧ e.1.rangeLen ≤ R
  /-- Width of the direct lookup. -/
  width : ft.width ≤ maxWidth

/-- The primary lookup requests at most 4096 slots. -/
theorem huff_slots {w : Nat} (hw : w ≤ maxWidth) : 2 ^ w ≤ 4096 :=
  Nat.pow_le_pow_right (n := 2) (j := maxWidth) (by decide) hw

/-- Actual table dimensions after B.3. -/
theorem HuffFields.fast {t : Table} {cs : CodedTable} {N P R : Nat}
    (fields : HuffFields t P R) (size : t.length ≤ N) (ok : assignCodes t = some cs) :
    FastBound (FastTable.ofCoded cs) N P R := by
  obtain ⟨n, _, lens⟩ := fields.coded size ok
  exact ⟨n, lens, Nat.min_le_right ..⟩

/-- Bounds on the retained array, secondary list and all numeric search keys. -/
theorem FastBound.storage {ft : FastTable} {N P R : Nat} (h : FastBound ft N P R) :
    ft.entries.size ≤ 4096 ∧ ft.nums.length ≤ N ∧
    ∀ e ∈ ft.nums, e.2.1 ≤ P ∧ e.2.2.1 < 2 ^ P ∧
      0 < e.2.2.2 ∧ e.2.2.2 ≤ 2 ^ maxPrefLen ∧ e.1.rangeLen ≤ R := by
  have hw : ft.window ≤ maxPrefLen := by rw [ft.window_eq]; exact Nat.min_le_right ..
  rw [ft.size_eq, ft.nums_eq, List.length_map]
  refine ⟨huff_slots h.width, h.count, ?_⟩
  intro e he
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
  obtain ⟨hp, hr⟩ := h.fields a ha
  simp only [numOfAt, scale_eq]
  exact ⟨hp, Nat.lt_of_lt_of_le (bitsToNat_lt _) (Nat.pow_le_pow_right (by decide) hp),
    Nat.pow_pos (by decide), Nat.pow_le_pow_right (by decide) (Nat.le_trans (Nat.sub_le ..) hw), hr⟩

private abbrev Slots := Array (Option (Line × Nat))

/-- Meter the actual sequence of slot updates in a single fill. -/
def meteredFill (e : Option (Line × Nat)) : Array (Option (Line × Nat)) → Nat → Nat →
    Nat × Array (Option (Line × Nat))
  | a, _, 0 => (0, a)
  | a, j, k+1 =>
    let next := meteredFill e (a.setIfInBounds j e) (j+1) k
    (next.1 + 1, next.2)

/-- Erasing the count recovers the production fill loop, which preserves size. -/
theorem meteredFill_eq (e : Option (Line × Nat)) (a : Array (Option (Line × Nat)))
    (j k : Nat) : meteredFill e a j k = (k, fillRange e a j k) ∧
      (meteredFill e a j k).2.size = a.size := by
  induction k generalizing j a with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    rw [meteredFill, fillRange, (ih _ _).1]
    exact ⟨rfl, by simp [size_fillRange]⟩

/-- The interval of every nonempty direct code fits the array. -/
theorem huff_fill_end (bits : List Bool) {w : Nat} (fits : bits.length ≤ w) :
    bitsToNat 0 bits * 2 ^ (w - bits.length) + 2 ^ (w - bits.length) ≤ 2 ^ w := by
  have a := Nat.mul_le_mul_right (2 ^ (w - bits.length)) (bitsToNat_lt bits)
  rw [Nat.succ_mul, ← Nat.pow_add, Nat.add_sub_of_le fits] at a
  exact a

private def meteredAdd (w : Nat) (a : Slots) (x : Line × List Bool) : Nat × Slots :=
  let n := x.2.length
  if 1 ≤ n ∧ n ≤ w then
    let s := 2 ^ (w - n)
    let m := meteredFill (some (x.1,n)) a (bitsToNat 0 x.2 * s) s
    (1 + n + n + m.1, m.2)
  else (1 + n, a)

private theorem meteredAdd_bounds (w : Nat) (a : Slots) (x : Line × List Bool) :
    (meteredAdd w a x).2 = addCode w a x ∧
    (meteredAdd w a x).2.size = a.size ∧
    (meteredAdd w a x).1 ≤ 1 + 2 * x.2.length + 2 ^ w := by
  unfold meteredAdd addCode
  simp only [scale_eq]
  split
  · rw [(meteredFill_eq ..).1]
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le w x.2.length)
    exact ⟨rfl, size_fillRange .., by dsimp only; omega⟩
  · exact ⟨rfl, rfl, by dsimp only; exact Nat.le_trans (by omega : 1 + x.2.length ≤ 1 + 2 * x.2.length) (Nat.le_add_right _ _)⟩

/-- Count each addCode call, length scan, optional numeric fold and actual fill. -/
def meteredEntries (w : Nat) : CodedTable → Array (Option (Line × Nat)) →
    Nat × Array (Option (Line × Nat))
  | [], a => (0,a)
  | x :: xs, a =>
    let m := meteredAdd w a x
    let tail := meteredEntries w xs m.2
    (m.1 + tail.1, tail.2)

/-- Cost and erasure for every suffix and every starting array. -/
theorem meteredEntries_eq (w : Nat) (cs : CodedTable) (a : Array (Option (Line × Nat))) :
    let m := meteredEntries w cs a
    m.2 = cs.foldl (addCode w) a ∧ m.2.size = a.size ∧
    m.1 ≤ (1 + 2 ^ w) * cs.length + 2 * codeStorage cs := by
  induction cs generalizing a with
  | nil => exact ⟨rfl, rfl, Nat.zero_le _⟩
  | cons x xs ih =>
    obtain ⟨eq, sz, cost⟩ := meteredAdd_bounds w a x
    obtain ⟨tail, size, work⟩ := ih (meteredAdd w a x).2
    have bits : codeStorage (x::xs) = x.2.length + codeStorage xs := rfl
    simp only [meteredEntries, List.foldl_cons, List.length_cons, bits,
      Nat.mul_succ (1 + 2 ^ w) xs.length]
    exact ⟨tail.trans (by rw [eq]), size.trans sz, by omega⟩

/-- Charge both direct and fallback widths for a fold and length scans.
The secondary list map charges one visit per line and three scans per code
(two lengths and the numeric fold). The entry loop counts actual writes. -/
def meteredFast (cs : CodedTable) : Nat × FastTable :=
  let w := widthOf cs
  let win := windowOf cs
  let arr := Array.replicate (2 ^ w) (none : Option (Line × Nat))
  let m := meteredEntries w cs arr
  have eq : m.2 = buildEntries cs w := (meteredEntries_eq w cs arr).1
  let scan := cs.length + codeStorage cs
  let nums := cs.length + 3 * codeStorage cs
  (2 * scan + arr.size + m.1 + nums,
    { codes := cs, width := w, entries := m.2
      window := win, window_eq := rfl
      nums := cs.map (numOfAt win), nums_eq := rfl
      size_eq := by rw [eq, size_buildEntries]
      entries_ok := by rw [eq]; exact allOK_buildEntries cs w })

/-- Worst-case construction work, counting a full array fill per code
even if prefixes overlap. -/
def fastBudget (N P : Nat) : Nat := 4096 + (4096 + 4) * N + 7 * (P * N)

/-- The prefix-bit storage bound also applies to code lists supplied
directly, without a B.3 assignment call. -/
theorem FastBound.bits {ft : FastTable} {N P R : Nat} (h : FastBound ft N P R) :
    codeStorage ft.codes ≤ P * N := by
  suffices ∀ cs : CodedTable, (∀ e ∈ cs, e.2.length ≤ P) →
      codeStorage cs ≤ P * cs.length from
    Nat.le_trans (this _ (fun e he => (h.fields e he).1)) (Nat.mul_le_mul_left _ h.count)
  intro cs
  induction cs with
  | nil => exact fun _ => Nat.zero_le _
  | cons e es ih =>
    intro a
    have head := a e (by simp)
    have tail := ih (fun x hx => a x (List.mem_cons_of_mem _ hx))
    change e.2.length + codeStorage es ≤ P * (es.length + 1)
    rw [Nat.mul_succ]
    omega

/-- Erasure and cost for any code list with a bound on aggregate bit length. -/
theorem meteredFast_eq {cs : CodedTable} {N P : Nat}
    (n : cs.length ≤ N) (bits : codeStorage cs ≤ P * N) :
    (meteredFast cs).2 = FastTable.ofCoded cs ∧ (meteredFast cs).1 ≤ fastBudget N P := by
  let w := widthOf cs
  let a := Array.replicate (2 ^ w) (none : Option (Line × Nat))
  obtain ⟨eq, _, cost⟩ := meteredEntries_eq w cs a
  have slots := huff_slots (show w ≤ maxWidth from Nat.min_le_right ..)
  have bound := Nat.le_trans cost (Nat.add_le_add
    (Nat.mul_le_mul (Nat.add_le_add_left slots 1) n) (Nat.mul_le_mul_left 2 bits))
  constructor
  · unfold meteredFast FastTable.ofCoded
    dsimp only
    unfold a w at eq
    simp only [eq, buildEntries]
  · change 2 * (cs.length + codeStorage cs) + a.size + (meteredEntries w cs a).1 +
      (cs.length + 3 * codeStorage cs) ≤ fastBudget N P
    have ha : a.size = 2 ^ w := Array.size_replicate
    unfold fastBudget
    omega

/-- Composition of assignment and lookup construction, including the
rejecting branch. The numeric phase is charged before inspecting its result. -/
def meteredTable (t : Table) : Nat × Option FastTable :=
  let m := meteredAssign t
  match m.2 with
  | none => (m.1, none)
  | some cs =>
    let f := meteredFast cs
    (m.1 + f.1, some f.2)

/-- B.3 rejection allocates no lookup table. Successful construction supplies
the invariant needed by the read bounds. -/
theorem meteredTable_eq {t : Table} {N P R : Nat} (fields : HuffFields t P R)
    (size : t.length ≤ N) :
    (meteredTable t).2 = FastTable.ofTable t ∧
    (meteredTable t).1 ≤ assignmentBudget N P + fastBudget N P ∧
    ∀ ft, FastTable.ofTable t = some ft → FastBound ft N P R := by
  obtain ⟨er, work, _⟩ := meteredAssign_bounds size
    (P := P) (fun e he => (fields e he).1)
  unfold meteredTable FastTable.ofTable
  dsimp only
  rw [er]
  cases ok : assignCodes t with
  | none => exact ⟨rfl, Nat.le_trans work (Nat.le_add_right _ _), by simp⟩
  | some cs =>
    have h := fields.fast size ok
    obtain ⟨eq, bound⟩ := meteredFast_eq (cs := cs) (P := P) h.count h.bits
    refine ⟨congrArg some eq, Nat.add_le_add work bound, ?_⟩
    intro ft he
    cases he
    exact h


/-- Count all lookahead probes including those beyond the end. -/
def meteredPeek (b : BitReader) (i acc : Nat) : Nat → Nat × Nat
  | 0 => (0, acc)
  | k+1 =>
    let m := meteredPeek b (i+1) (2 * acc + (if b.bitAtPad i then 1 else 0)) k
    (m.1+1, m.2)

/-- A padded lookahead always makes exactly k probes. -/
theorem meteredPeek_eq (b : BitReader) (i acc k : Nat) :
    meteredPeek b i acc k = (k, b.peekBitsPadAux i acc k) := by
  induction k generalizing i acc with
  | zero => rfl
  | succ k ih => simp only [meteredPeek, ih, BitReader.peekBitsPadAux]

/-- Count attempts up to and including the first failed bit read. -/
def meteredRead (b : BitReader) (acc : Nat) : Nat → Nat × Except Error (Nat × BitReader)
  | 0 => (0, .ok (acc, b))
  | k+1 =>
    match BitSource.readBit b with
    | .error e => (1, .error e)
    | .ok (v, s) =>
      let m := meteredRead s (2 * acc + (if v then 1 else 0)) k
      (m.1+1, m.2)

/-- Attempt bound for arbitrary initial accumulator. -/
theorem meteredRead_aux (b : BitReader) (acc k : Nat) :
    (meteredRead b acc k).2 = BitSource.readBitsAux b acc k ∧
    (meteredRead b acc k).1 ≤ k := by
  induction k generalizing b acc with
  | zero => exact ⟨rfl, Nat.le_refl _⟩
  | succ k ih =>
    simp only [meteredRead, BitSource.readBitsAux]
    cases BitSource.readBit b with
    | error e => exact ⟨rfl, Nat.succ_le_succ (Nat.zero_le _)⟩
    | ok x =>
      obtain ⟨v,s⟩ := x
      obtain ⟨eq,cost⟩ := ih s (2 * acc + (if v then 1 else 0))
      exact ⟨eq, Nat.succ_le_succ cost⟩

/-- Erase to the public reader. -/
theorem meteredRead_eq (b : BitReader) (k : Nat) :
    (meteredRead b 0 k).2 = b.readBits k ∧ (meteredRead b 0 k).1 ≤ k :=
  meteredRead_aux b 0 k

/-- Skip once, dispatch only after success and read only non-OOB values. -/
def meteredHit (l : Line) (n : Nat) (b : BitReader) :
    Nat × Except Error (Option Int × BitReader) :=
  match b.skipBits n with
  | .error e => (1, .error e)
  | .ok b1 =>
    if l.kind = .oob then (2, .ok (none, b1))
    else
      let m := meteredRead b1 0 l.rangeLen
      (2 + m.1, match m.2 with
      | .ok (off, b') =>
        .ok (some (if l.kind = .lower then l.rangeLow - (off : Int) else l.rangeLow + (off : Int)), b')
      | .error e => .error e)

/-- Both code truncation and range truncation preserve the exact error. -/
theorem meteredHit_eq (l : Line) (n : Nat) (b : BitReader) :
    (meteredHit l n b).2 = finishHit l n b ∧ (meteredHit l n b).1 ≤ 2 + l.rangeLen := by
  unfold meteredHit finishHit
  cases b.skipBits n with
  | error e => exact ⟨rfl, by dsimp; omega⟩
  | ok s =>
    simp only [readValueR]
    split
    · exact ⟨rfl, Nat.le_add_right ..⟩
    · obtain ⟨eq,cost⟩ := meteredRead_eq s l.rangeLen
      simp only [eq]
      exact ⟨rfl, Nat.add_le_add_left cost 2⟩

/-- First matching numeric key terminates the search. -/
def meteredFind (win : Nat) : List (Line × Nat × Nat × Nat) →
    Nat × Option (Line × Nat × Nat × Nat)
  | [] => (0, none)
  | x::xs =>
    if decide (x.2.1 ≤ maxPrefLen) && win / x.2.2.2 == x.2.2.1 then (1, some x)
    else
      let m := meteredFind win xs
      (m.1+1, m.2)

/-- Even a full miss visits each secondary entry at most once. -/
theorem meteredFind_eq (win : Nat) (xs : List (Line × Nat × Nat × Nat)) :
    (meteredFind win xs).2 = slowFind xs win ∧ (meteredFind win xs).1 ≤ xs.length := by
  unfold slowFind
  induction xs with
  | nil => exact ⟨rfl, Nat.zero_le _⟩
  | cons x xs ih =>
    simp only [meteredFind, List.find?_cons]
    cases hx : (decide (x.2.1 ≤ maxPrefLen) && win / x.2.2.2 == x.2.2.1) with
    | true => exact ⟨rfl, Nat.succ_le_succ (Nat.zero_le _)⟩
    | false => exact ⟨ih.1, Nat.succ_le_succ ih.2⟩

/-- Advance at most P + R bits and retain the original backing store. -/
def HuffAdvance (b : BitReader) (P R : Nat) (out : Except Error (Option Int × BitReader)) : Prop :=
  ∀ v s, out = .ok (v, s) →
    s.data = b.data ∧ s.stop = b.stop ∧ s.stage = b.stage ∧
    b.bpos ≤ s.bpos ∧ s.bpos ≤ b.bpos + P + R

/-- The skip count and number of range bits together bound consumption. -/
theorem hit_advance {l : Line} {n P R : Nat} (hn : n ≤ P) (hr : l.rangeLen ≤ R)
    (b : BitReader) : HuffAdvance b P R (finishHit l n b) := by
  intro v s ok
  unfold finishHit at ok
  cases hs : b.skipBits n with
  | error e => simp [hs] at ok
  | ok t =>
    obtain ⟨pos,hd,ht,hg,_⟩ := BitReader.skipBits_spec hs
    simp only [hs, readValueR] at ok
    split at ok
    · cases ok
      exact ⟨hd,ht,hg,by omega,by omega⟩
    · cases hw : t.readBits l.rangeLen with
      | error e => simp [hw] at ok
      | ok pair =>
        obtain ⟨off,u⟩ := pair
        have hk := (Spec.HuffmanEquiv.readBits_spec hw).1
        obtain ⟨u',he,_,hp,hd',ht',hg'⟩ := BitReader.readBits_ok hk
        rw [hw] at he ok
        cases he
        cases ok
        exact ⟨hd'.trans hd, ht'.trans ht, hg'.trans hg, by omega, by omega⟩

/-- Count both lookaheads when required, one array access and the work
of the selected search and hit branches. -/
def meteredDecode (ft : FastTable) (b : BitReader) :
    Nat × Except Error (Option Int × BitReader) :=
  let p := meteredPeek b b.bpos 0 ft.width
  have hi : p.2 < ft.entries.size := by
    unfold p
    rw [meteredPeek_eq, ft.size_eq]
    exact peekBitsPad_lt b _
  match ft.entries[p.2] with
  | some (l,n) =>
    let hit := meteredHit l n b
    (p.1 + 1 + hit.1, hit.2)
  | none =>
    let q := meteredPeek b b.bpos 0 ft.window
    let m := meteredFind q.2 ft.nums
    let cost := p.1 + 1 + q.1 + m.1
    match m.2 with
    | none => (cost, .error (Error.malformed .huffman (b.bpos / 8)))
    | some x =>
      let hit := meteredHit x.1 x.2.1 b
      (cost + hit.1, hit.2)

/-- Per-value work, including a complete fallback scan. -/
def huffReadBudget (N R : Nat) : Nat := maxWidth + 1 + maxPrefLen + N + 2 + R

/-- The work bound also applies to unsuccessful decodes. No reader
advancement hypothesis or table validity assumption is required. -/
theorem FastBound.decode {ft : FastTable} {N P R : Nat} (h : FastBound ft N P R)
    (b : BitReader) :
    (meteredDecode ft b).2 = ft.decode b ∧
    (meteredDecode ft b).1 ≤ huffReadBudget N R ∧ HuffAdvance b P R (ft.decode b) := by
  have hw := h.width
  have hi : b.peekBitsPad ft.width < ft.entries.size := by
    rw [ft.size_eq]
    exact peekBitsPad_lt b _
  unfold meteredDecode FastTable.decode huffReadBudget
  have pad (k : Nat) : b.peekBitsPadAux b.bpos 0 k = b.peekBitsPad k := rfl
  simp only [meteredPeek_eq, pad, Huffman.peek_eq]
  cases he : ft.entries[b.peekBitsPad ft.width]'hi with
  | some x =>
    obtain ⟨l,n⟩ := x
    obtain ⟨_,c,hc,hl,_⟩ := ft.entries_ok _ hi l n he
    obtain ⟨hp,hr⟩ := h.fields _ hc
    change c.length ≤ P at hp
    change l.rangeLen ≤ R at hr
    obtain ⟨eq,cost⟩ := meteredHit_eq l n b
    exact ⟨eq, by dsimp only; omega, hit_advance (hl ▸ hp) hr b⟩
  | none =>
    have hw' : ft.window ≤ maxPrefLen := by rw [ft.window_eq]; exact Nat.min_le_right ..
    obtain ⟨_,len,keys⟩ := h.storage
    obtain ⟨eq,cost⟩ := meteredFind_eq (b.peekBitsPad ft.window) ft.nums
    simp only [eq]
    cases hs : slowFind ft.nums (b.peekBitsPad ft.window) with
    | none => exact ⟨rfl, by dsimp only; omega, by intro _ _ ok; cases ok⟩
    | some x =>
      unfold slowFind at hs
      obtain ⟨hp,_,_,_,hr⟩ := keys x (List.mem_of_find?_eq_some hs)
      obtain ⟨er,c⟩ := meteredHit_eq x.1 x.2.1 b
      exact ⟨er, by dsimp only; omega, hit_advance hp hr b⟩

/-- Charge one result inspection in the non-OOB wrapper. -/
def meteredNoOOB (ft : FastTable) (b : BitReader) : Nat × Except Error (Int × BitReader) :=
  let m := meteredDecode ft b
  (m.1 + 1, match m.2 with
    | .ok (some v,s) => .ok (v,s)
    | .ok (none,_) => .error (Error.malformed .huffman (b.bpos / 8) 1)
    | .error e => .error e)

/-- Rejecting an OOB marker requires no additional reads. -/
theorem FastBound.decodeNoOOB {ft : FastTable} {N P R : Nat} (h : FastBound ft N P R)
    (b : BitReader) :
    (meteredNoOOB ft b).2 = ft.decodeNoOOB b ∧
    (meteredNoOOB ft b).1 ≤ huffReadBudget N R + 1 := by
  obtain ⟨eq,work,_⟩ := h.decode b
  unfold meteredNoOOB FastTable.decodeNoOOB
  simp only [eq]
  exact ⟨rfl, Nat.succ_le_succ work⟩

end JBIG2.Resources
