import JBIG2.Bytes
import JBIG2.Bitmap
import JBIG2Spec.Mmr

/-!
# Fast MMR decoding (Plan.md §4 C7, §5.2 "MMR", §6; T.88 6.2.6; ITU-T T.6)

The table-driven MMR decoder over the byte-backed `BitReader`, writing packed rows into a
`Bitmap`. It is the fast counterpart of `JBIG2.Spec.Mmr.decode` (`JBIG2Spec/Mmr.lean`, which
holds the rules, the strictness decisions and the clamping, and is read first) and mirrors
its structure function by function, so that C7 (task 3.8b: fast = spec on every input) can
be proved step by step:

| spec (`JBIG2.Spec.Mmr`)          | here (`JBIG2.Mmr`)                                     |
|----------------------------------|--------------------------------------------------------|
| `lookup` / `readCode`            | `CodeTable.find?` / `readCode` (table + `slowCode`)    |
| `readRun`                        | `readRun` (accumulator; same sum, same fuel)           |
| `nextChange`, `b1`, `b2`         | `changesOf` (reference row) + `firstAbove`, `refB1B2`  |
| `vTarget`                        | `target` (see `target_eq`)                             |
| `paint`                          | `paint` (byte-level fills of the packed row)           |
| `passStep`/`verticalStep`/`horizontalStep` | the three branches of `rowLoop`              |
| `RowState` (`row`, `a0`, `black`)| bitmap row `y`, `a0`/`start` (`start` ↔ `a0 = none`), `black` |
| `decodeRow`, `decodeRows`        | `decodeRow`, `decodeRows` (same fuel)                  |
| `skipEofb`, `align`, `decode`    | `skipEofb`, `BitReader.toReader`, `decode`             |

## Codes: lookup tables with proof fields (`CodeTable`)

A `CodeTable α` holds the spec's code list (`codes`), a width `W` and `2^W` entries indexed
by the next `W` bits (zero-padded past the end of the data). The entry of index `i` is
`some (v, n)` only when `(c, v)` is a code of the list with `c.length = n ≤ W` and `c` the
first `n` bits of `i` (`EntryOK`, the proof field `entries_ok`, as in
`JBIG2.Huffman.FastTable`). The tables: modes `W = 12` (`modeTable`), white and black runs
`W = 13` (`whiteTable`, `blackTable`) — every code fits (`Spec.Mmr.code_lengths`), so one
lookup decodes any code.

`readCode t kind b`: peek `W` bits (`peekPad`, four bytes and a shift); an entry
`some (v, n)` whose code lies within the data is consumed. Every other case — no entry (an
invalid code, or the end of the data inside the window) and an entry whose code runs past
the end — goes to `slowCode`, which applies the spec's own rule to the next
`min W bitsLeft` bits: the first code of the list that is a prefix of them (`lookup`), else
`truncated` when they are a proper prefix of some code, else `malformed` with `a = kind`.
Soundness of the entries needs no completeness proof: a missing entry only costs time.

## Rows: changing-element arrays

The reference row is not kept as pixels but as its **changing elements** (`changesOf`): the
strictly increasing columns `x < w` whose pixel differs from pixel `x − 1` (pixel `−1`
white), computed from the packed row just decoded (whole bytes `0x00`/`0xFF` equal to the
current colour are skipped). Element `k` starts a black run iff `k` is even. Then, with
`C` the array and `C[k]` read as `w` past its end (`getD`):

* `nextChange ref w none = C[0]`; for `x < w`, `nextChange ref w (some x) = C[k]` with `k`
  the first index such that `C[k] > x` (`firstAbove`, which resumes from the index of the
  previous search when that is still valid, else from 0 — `a0` normally moves right);
* `b1`: from `k`, step once more when `C[k]` exists and has `a0`'s colour (`k` even ↔
  black); `b2 = C[k1 + 1]` when `b1 < w`, else `b1` (`refB1B2`).

The current row is painted in place, as the spec paints its `List Bool` row by OR, so the
odd cases the spec admits (a white `a0` moving left after `VL`, overlapping runs) need no
special handling: the reference array of the next row is computed from the pixels. The
abstraction for C7: spec row `y` = `(bm.toSpec).rows[y]`, spec reference row = the
previous one (all white for row 0), `RowState.a0 = if start then none else some a0`.

## Errors and positions

Exactly the spec's: `malformed` `a = 1` (mode code), `a = 2` (run code), `a = 3`
(extension), `a = 4` (`EOL`/`EOFB` inside the rows), `a = 5` (fuel; unreachable as in the
spec), `truncated` at the end of the data; all with stage `.mmr`. Offsets are **absolute**
byte offsets `bpos / 8` of the reader; since `decode` starts on the reader's byte position
`p` (bit `8p`), they are the spec's offsets (counted from the start of its bit list) plus
`p`. After the rows: optional `EOFB` (the next 24 bits are `0x001001`), then the next whole
byte (`toReader`, which rounds up; the list start is byte-aligned, so this is the spec's
`align`). `decode` checks the size against `Limits` (`checkBitmapSize`, stage `.mmr`) before
allocating; the spec has no limits, so C7 is stated for sizes that pass the check.

Unknown-length generic regions (T.88 7.2.7): the row count is the last 4 bytes of the
segment data, not the region information's height — the caller (task 3.9) passes it as `h`.

## Performance notes

Table-driven code reads (one array access per code), runs painted by whole bytes, the
reference row scanned by absolute byte index. A mixed byte is loaded once and its eight
bit positions are unrolled. Loop state is passed as separate arguments, not a record.
Every loop runs on explicit fuel: a row on `bitsLeft + 1` mode codes (each consumes a bit),
a run on `bitsLeft + 1` codes, the rows by structural recursion on `h`, the reference scan
on `w + 1` steps, a search on `C.size + 1` steps.

## Sources

The decoding rules are the spec's (`JBIG2Spec/Mmr.lean`: jbig2dec `jbig2_mmr.c` at
`27817ffbb6aa4ba9d3ef4601538c1f83a74de5b9`, hayro-ccitt at
`82b252bc7431a7ba9e196620ae2a278d33e8905d`). The byte-skipping change search and byte-level
run fills follow the techniques of safe-pdf's CCITT decoder
(`Beneficial-AI-Foundation/safe-pdf@b43a667`, `SafePdf/Quarantine/CCITT.lean`, a MuPDF
port); no code was copied. **Caveat:** neither T.6 nor T.88 was read (`docs/standard.md`
§1); the rules are from those secondary sources.
-/

namespace JBIG2.Mmr

open JBIG2
open JBIG2.Spec.Mmr (Mode lookup)

/-! ## Lookup tables -/

/-- An entry of a lookup table of width `W` for index `i` is sound: `some (v, n)` names a
code `(c, v)` of `t` of length `n ≤ W` whose bits are the first `n` of the `W`-bit index `i`
(`bitsToNat 0 c = i / 2^(W − n)`). -/
def EntryOK {α : Type} (t : List (List Bool × α)) (W i : Nat) (e : Option (α × Nat)) : Prop :=
  ∀ v n, e = some (v, n) →
    n ≤ W ∧ ∃ c, (c, v) ∈ t ∧ c.length = n ∧ bitsToNat 0 c = i / 2 ^ (W - n)

/-- A lookup table for a code list, with its proof fields. -/
structure CodeTable (α : Type) where
  /-- The spec's code list (`(code bits, value)`, first bit first). -/
  codes : List (List Bool × α)
  /-- The lookup width `W`. -/
  width : Nat
  /-- `2^W` entries indexed by the next `W` bits. -/
  entries : Array (Option (α × Nat))
  /-- The table has exactly `2^W` entries. -/
  size_eq : entries.size = 2 ^ width
  /-- Every entry is sound. -/
  entries_ok : ∀ i (h : i < entries.size), EntryOK codes width i entries[i]

/-- Writes `e` at the `k` indices from `j` (`setIfInBounds`). -/
def fillRange {β : Type} (e : β) : Array β → (j k : Nat) → Array β
  | arr, _, 0 => arr
  | arr, j, k + 1 => fillRange e (arr.setIfInBounds j e) (j + 1) k

/-- Adds one code: a code of length `1 ≤ n ≤ W` and value `v` fills the indices
`[v·2^(W−n), (v+1)·2^(W−n))`. -/
def addCode {α : Type} (W : Nat) (arr : Array (Option (α × Nat))) (x : List Bool × α) :
    Array (Option (α × Nat)) :=
  let n := x.1.length
  if 1 ≤ n ∧ n ≤ W then
    let s := 2 ^ (W - n)
    fillRange (some (x.2, n)) arr (bitsToNat 0 x.1 * s) s
  else arr

/-- The entries of the lookup table of width `W` of a code list. -/
def buildEntries {α : Type} (t : List (List Bool × α)) (W : Nat) : Array (Option (α × Nat)) :=
  t.foldl (addCode W) (Array.replicate (2 ^ W) none)

/-- `fillRange` keeps the size. -/
theorem size_fillRange {β : Type} (e : β) :
    ∀ (k j : Nat) (arr : Array β), (fillRange e arr j k).size = arr.size := by
  intro k
  induction k with
  | zero => intro j arr; rfl
  | succ k ih => intro j arr; simp only [fillRange]; rw [ih]; simp

/-- The lookup table has `2^W` entries. -/
theorem size_buildEntries {α : Type} (t : List (List Bool × α)) (W : Nat) :
    (buildEntries t W).size = 2 ^ W := by
  unfold buildEntries
  suffices ∀ (l : List (List Bool × α)) (arr : Array (Option (α × Nat))),
      (l.foldl (addCode W) arr).size = arr.size by rw [this]; simp
  intro l
  induction l with
  | nil => intro arr; rfl
  | cons x l ih =>
    intro arr
    simp only [List.foldl_cons]
    rw [ih]
    simp only [addCode]
    split
    · exact size_fillRange _ _ _ _
    · rfl

/-- All entries of an array are sound. -/
def AllOK {α : Type} (t : List (List Bool × α)) (W : Nat) (arr : Array (Option (α × Nat))) :
    Prop :=
  ∀ i (h : i < arr.size), EntryOK t W i arr[i]

/-- Writing a sound entry keeps every entry sound. -/
theorem allOK_set {α : Type} {t : List (List Bool × α)} {W : Nat}
    {arr : Array (Option (α × Nat))} (h : AllOK t W arr) (j : Nat) (e : Option (α × Nat))
    (he : EntryOK t W j e) : AllOK t W (arr.setIfInBounds j e) := by
  intro i hi
  rw [Array.getElem_setIfInBounds]
  split
  · subst_vars; exact he
  · exact h i (by simpa using hi)

/-- Filling a range with an entry sound on it keeps every entry sound. -/
theorem allOK_fillRange {α : Type} {t : List (List Bool × α)} {W : Nat} (e : Option (α × Nat)) :
    ∀ (k j : Nat) (arr : Array (Option (α × Nat))), AllOK t W arr →
      (∀ i, j ≤ i → i < j + k → EntryOK t W i e) → AllOK t W (fillRange e arr j k) := by
  intro k
  induction k with
  | zero => intro j arr h _; exact h
  | succ k ih =>
    intro j arr h he
    simp only [fillRange]
    exact ih (j + 1) _ (allOK_set h j e (he j (Nat.le_refl _) (by omega)))
      (fun i h1 h2 => he i (by omega) (by omega))

/-- Adding a code of the list keeps every entry sound. -/
theorem allOK_addCode {α : Type} {t : List (List Bool × α)} {W : Nat}
    {arr : Array (Option (α × Nat))} (h : AllOK t W arr) (x : List Bool × α) (hx : x ∈ t) :
    AllOK t W (addCode W arr x) := by
  simp only [addCode]
  split
  · rename_i hn
    apply allOK_fillRange _ _ _ _ h
    intro i h1 h2 v n he
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine ⟨hn.2, x.1, hx, rfl, ?_⟩
    have hp : 0 < 2 ^ (W - x.1.length) := Nat.pos_of_ne_zero (by simp)
    generalize 2 ^ (W - x.1.length) = s at hp h1 h2 ⊢
    generalize bitsToNat 0 x.1 = v at h1 h2 ⊢
    have h3 : v * s ≤ i := h1
    have h4 : i < (v + 1) * s := by rw [Nat.add_mul, Nat.one_mul]; exact h2
    exact (Nat.div_eq_of_lt_le h3 h4).symm
  · exact h

/-- Every entry of the built lookup table is sound. -/
theorem allOK_buildEntries {α : Type} (t : List (List Bool × α)) (W : Nat) :
    AllOK t W (buildEntries t W) := by
  unfold buildEntries
  suffices ∀ (l : List (List Bool × α)), (∀ x ∈ l, x ∈ t) →
      ∀ (arr : Array (Option (α × Nat))), AllOK t W arr → AllOK t W (l.foldl (addCode W) arr) by
    apply this t (fun _ h => h)
    intro i hi v n he
    simp at he
  intro l
  induction l with
  | nil => intro _ arr h; exact h
  | cons x l ih =>
    intro hl arr h
    simp only [List.foldl_cons]
    exact ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)) _
      (allOK_addCode h x (hl x (List.mem_cons_self ..)))

/-- The lookup table of width `W` of a code list. -/
def CodeTable.build {α : Type} (t : List (List Bool × α)) (W : Nat) : CodeTable α where
  codes := t
  width := W
  entries := buildEntries t W
  size_eq := size_buildEntries t W
  entries_ok := allOK_buildEntries t W

/-- The mode table: 12-bit lookahead (the longest mode code, `EOL`, has 12 bits). -/
def modeTable : CodeTable Mode := CodeTable.build Spec.Mmr.modeCodes 12

/-- The white run-length table: 13-bit lookahead (`Spec.Mmr.whiteCodes`). -/
def whiteTable : CodeTable Nat := CodeTable.build Spec.Mmr.whiteCodes 13

/-- The black run-length table: 13-bit lookahead (`Spec.Mmr.blackCodes`). -/
def blackTable : CodeTable Nat := CodeTable.build Spec.Mmr.blackCodes 13

/-- The run-length table of a colour (`true` = black); its codes are `Spec.Mmr.runCodes`. -/
@[inline] def runTable (black : Bool) : CodeTable Nat := if black then blackTable else whiteTable

/-- `runTable` holds the spec's run codes of the colour. -/
theorem runTable_codes (black : Bool) : (runTable black).codes = Spec.Mmr.runCodes black := by
  cases black <;> rfl

/-! ## Reading bits -/

/-- Byte `i` of the reader's range as a `UInt64`; 0 past the end. -/
@[inline] def byteOr0 (b : BitReader) (i : Nat) : UInt64 :=
  if h : i < b.stop then (b.data.get i (Nat.lt_of_lt_of_le h b.stop_le)).toUInt64 else 0

/-- The next `k ≤ 25` bits as a number, first bit most significant, zero past the end,
without consuming them: four bytes from `bpos / 8` and a shift. Equal to
`BitReader.peekBitsPad b k` for `k ≤ 25` (tested in `Tests/Mmr.lean`). -/
@[inline] def peekPad (b : BitReader) (k : Nat) : Nat :=
  let i := b.bpos / 8
  let v : UInt64 := (byteOr0 b i <<< 24) ||| (byteOr0 b (i + 1) <<< 16) |||
    (byteOr0 b (i + 2) <<< 8) ||| byteOr0 b (i + 3)
  ((v >>> (32 - b.bpos % 8 - k).toUInt64) &&& ((1 <<< k.toUInt64) - 1)).toNat

/-- Moves `n` bits on (the caller has checked that they are there). -/
@[inline] def advance (b : BitReader) (n : Nat) (h : b.bpos + n ≤ 8 * b.stop) : BitReader :=
  { b with bpos := b.bpos + n, bpos_le := h }

/-- The next `k` bits as a list (`false` past the end): the window of the slow path. -/
def nextBits (b : BitReader) (k : Nat) : List Bool :=
  (List.range k).map fun j => b.bitAtPad (b.bpos + j)

/-- The first code of `t` that is a prefix of `bits`: its value and length (the spec's
`lookup`, returning the length instead of the rest). -/
def CodeTable.find? {α : Type} (t : List (List Bool × α)) (bits : List Bool) :
    Option (α × Nat) :=
  t.findSome? fun e => if e.1 <+: bits then some (e.2, e.1.length) else none

/-- The slow path of `readCode`: the spec's rule on the next `min W bitsLeft` bits — the
first code that is a prefix of them, else `truncated` when they are a proper prefix of a
code (the data end inside it), else `malformed` with `a = kind`. -/
def slowCode {α : Type} (t : CodeTable α) (kind : Nat) (b : BitReader) :
    Except Error (α × BitReader) :=
  let bits := nextBits b (min t.width b.bitsLeft)
  match CodeTable.find? t.codes bits with
  | some (v, n) =>
    if h : b.bpos + n ≤ 8 * b.stop then .ok (v, advance b n h)
    else .error (Error.truncated .mmr (b.bpos / 8))
  | none =>
    if t.codes.any (fun e => decide (bits <+: e.1)) then .error (Error.truncated .mmr (b.bpos / 8))
    else .error (Error.malformed .mmr (b.bpos / 8) (a := kind))

/-- Reads one code of table `t` (the spec's `readCode`): one table lookup on the next `W`
bits; the slow path when the entry is empty or its code runs past the end of the data. -/
@[inline] def readCode {α : Type} (t : CodeTable α) (kind : Nat) (b : BitReader) :
    Except Error (α × BitReader) :=
  let i := peekPad b t.width
  if hi : i < t.entries.size then
    match t.entries[i] with
    | some (v, n) =>
      if h : b.bpos + n ≤ 8 * b.stop then .ok (v, advance b n h) else slowCode t kind b
    | none => slowCode t kind b
  else slowCode t kind b

/-- Reads one run length of colour `black` (the spec's `readRun`): make-up codes (≥ 64)
until a terminating code (< 64), summed onto `acc`. `fuel` bounds the number of codes. -/
def readRun (black : Bool) : (fuel : Nat) → BitReader → Nat → Except Error (Nat × BitReader)
  | 0, b, _ => .error (Error.malformed .mmr (b.bpos / 8) (a := 5))
  | fuel + 1, b, acc =>
    match readCode (runTable black) 2 b with
    | .error e => .error e
    | .ok (v, b') =>
      if v < 64 then .ok (acc + v, b')
      else readRun black fuel b' (acc + v)

/-! ## The reference row: changing elements -/

/-- The changing elements of row `y` of `bm` from column `x` on, given the colour `col` of
pixel `x − 1`, appended to `acc`: whole bytes equal to the colour are skipped. `fuel`
bounds the steps (`w + 1` suffice: each step advances `x`). -/
def changesFrom (bm : Bitmap) (y : Nat) : (fuel x : Nat) → (col : Bool) → Array Nat → Array Nat
  | 0, _, _, acc => acc
  | fuel + 1, x, col, acc =>
    if bm.width ≤ x then acc
    else if x % 8 == 0 && x + 8 ≤ bm.width &&
        bm.rowByte y (x / 8) == (if col then (0xFF : UInt8) else 0) then
      changesFrom bm y fuel (x + 8) col acc
    else
      let p := Bitmap.bitAt (bm.rowByte y (x / 8)) (x % 8)
      if p != col then changesFrom bm y fuel (x + 1) p (acc.push x)
      else changesFrom bm y fuel (x + 1) col acc

/-- Append the column if the incoming pixel differs from its predecessor. -/
@[inline] private def pushChange (acc : Array Nat) (x : Nat) (prev p : Bool) : Array Nat :=
  if p != prev then acc.push x else acc

/-- Scan a mixed byte with constant bit positions, in column order. -/
@[inline] private def scanByte (v : UInt8) (x : Nat) (col : Bool) (acc : Array Nat) : Array Nat :=
  let p := Bitmap.bitAt v
  let acc := pushChange acc x col (p 0)
  let acc := pushChange acc (x + 1) (p 0) (p 1)
  let acc := pushChange acc (x + 2) (p 1) (p 2)
  let acc := pushChange acc (x + 3) (p 2) (p 3)
  let acc := pushChange acc (x + 4) (p 3) (p 4)
  let acc := pushChange acc (x + 5) (p 4) (p 5)
  let acc := pushChange acc (x + 6) (p 5) (p 6)
  pushChange acc (x + 7) (p 6) (p 7)

/-- Visit the full bytes in a row by absolute index. Each byte accounts for one
uniform skip or eight pixel steps of `changesFrom`. Delegate at most seven final
pixels to that scan, with the remaining fuel. -/
private def scanBytes (bm : Bitmap) (y : Nat) :
    (n i : Nat) → i + n ≤ bm.data.size → Nat → Nat → Bool → Array Nat → Array Nat
  | 0, _, _, x, fuel, col, acc => changesFrom bm y fuel x col acc
  | n + 1, i, hi, x, fuel, col, acc =>
    let v := bm.data[i]'(by omega)
    if v == (if col then 0xFF else 0) then
      scanBytes bm y n (i + 1) (by omega) (x + 8) (fuel - 1) col acc
    else
      scanBytes bm y n (i + 1) (by omega) (x + 8) (fuel - 8) (Bitmap.bitAt v 7)
        (scanByte v x col acc)

private theorem nextByte (i : USize) (h : i.toNat + 1 < USize.size) :
    (i + 1).toNat = i.toNat + 1 := by
  rw [USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt h]

private theorem nextColumn (x : USize) (h : x.toNat + 8 < USize.size) :
    (x + 8).toNat = x.toNat + 8 := by
  rw [USize.toNat_add, show (8 : USize).toNat = 8 by simp, Nat.mod_eq_of_lt h]

-- The end positions of both cursors are checked once, before the row.
private def scanWide (bm : Bitmap) (y n : Nat) (i x : USize)
    (hi : i.toNat + n ≤ bm.data.size) (hu : i.toNat + n < USize.size)
    (hx : x.toNat + 8 * n < USize.size) (fuel : Nat) (col : Bool)
    (acc : Array Nat) : Array Nat :=
  match n with
  | 0 => changesFrom bm y fuel x.toNat col acc
  | n + 1 =>
    let v := bm.data.uget i (by omega)
    have hi' : (i + 1).toNat + n ≤ bm.data.size := by rw [nextByte i (by omega)]; omega
    have hu' : (i + 1).toNat + n < USize.size := by rw [nextByte i (by omega)]; omega
    have hx' : (x + 8).toNat + 8 * n < USize.size := by rw [nextColumn x (by omega)]; omega
    if v == (if col then 0xFF else 0) then
      scanWide bm y n (i + 1) (x + 8) hi' hu' hx' (fuel - 1) col acc
    else
      scanWide bm y n (i + 1) (x + 8) hi' hu' hx' (fuel - 8) (Bitmap.bitAt v 7)
        (scanByte v x.toNat col acc)

private theorem scanWide_eq (bm : Bitmap) (y n : Nat) (i x : USize)
    (hi : i.toNat + n ≤ bm.data.size) (hu : i.toNat + n < USize.size)
    (hx : x.toNat + 8 * n < USize.size) (fuel : Nat) (col : Bool) (acc : Array Nat) :
    scanWide bm y n i x hi hu hx fuel col acc =
      scanBytes bm y n i.toNat hi x.toNat fuel col acc := by
  induction n generalizing i x fuel col acc with
  | zero => rfl
  | succ n ih =>
    rw [scanWide, scanBytes]
    simp only [ih, nextByte i (by omega), nextColumn x (by omega)]
    rfl

/-- A proof model for the unrolled byte scan. Process the last `n` bits starting
at bit `k` and return the final colour as well as the accumulated changes. -/
private def scanBits (v : UInt8) (x : Nat) :
    Nat → Nat → Bool → Array Nat → Bool × Array Nat
  | 0, _, col, acc => (col, acc)
  | n + 1, k, col, acc =>
    let p := Bitmap.bitAt v k
    scanBits v x n (k + 1) p (pushChange acc (x + k) col p)

private theorem scanBits_eq (bm : Bitmap) (y x : Nat) (v : UInt8)
    (hx : x % 8 = 0) (hw : x + 8 ≤ bm.width) (hv : bm.rowByte y (x / 8) = v)
    (n k fuel : Nat) (col : Bool) (acc : Array Nat) (hk : k + n = 8) (hf : n ≤ fuel)
    (hs : k = 0 → (v == (if col then (0xFF : UInt8) else 0)) ≠ true) :
    changesFrom bm y fuel (x + k) col acc =
      changesFrom bm y (fuel - n) (x + 8) (scanBits v x n k col acc).1
        (scanBits v x n k col acc).2 := by
  induction n generalizing k fuel col acc with
  | zero =>
    have : k = 8 := by omega
    subst k
    rfl
  | succ n ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have skip : ((x + k) % 8 == 0 && decide (x + k + 8 ≤ bm.width) &&
          bm.rowByte y ((x + k) / 8) == (if col then (0xFF : UInt8) else 0)) ≠ true := by
        intro eq
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at eq
        obtain ⟨⟨h, _⟩, e⟩ := eq
        apply hs (by omega)
        rw [show (x + k) / 8 = x / 8 by omega, hv] at e
        exact beq_iff_eq.mpr e
      rw [changesFrom, ite_eq_right (by omega), ite_eq_right skip,
        show (x + k) / 8 = x / 8 by omega, hv, show (x + k) % 8 = k by omega]
      simp only [scanBits, Nat.succ_sub_succ_eq_sub, Nat.add_assoc]
      rw [← ih (k + 1) fuel (Bitmap.bitAt v k) (pushChange acc (x + k) col (Bitmap.bitAt v k))
        (by omega) (by omega) (by omega)]
      unfold pushChange
      split
      · rfl
      · rename_i he
        rw [show Bitmap.bitAt v k = col by simpa using he]

private theorem scanBytes_eq (bm : Bitmap) (y : Nat) (hy : y < bm.height)
    (n i : Nat) (hi : i + n ≤ bm.data.size) (x fuel : Nat) (col : Bool) (acc : Array Nat)
    (hx : x % 8 = 0) (hw : x + 8 * n ≤ bm.width) (hf : 8 * n < fuel)
    (hidx : i = y * bm.stride + x / 8) :
    scanBytes bm y n i hi x fuel col acc = changesFrom bm y fuel x col acc := by
  induction n generalizing i x fuel col acc with
  | zero => rfl
  | succ n ih =>
    have hv : bm.rowByte y (x / 8) = bm.data[i]'(by omega) := by
      subst i
      unfold Bitmap.rowByte
      rw [dite_eq_left ⟨hy, Bitmap.div8_lt_strideOf (by omega)⟩]
    rw [scanBytes]
    by_cases he : (bm.data[i]'(by omega) == (if col then (0xFF : UInt8) else 0)) = true
    · rw [ite_eq_left he]
      cases fuel with
      | zero => omega
      | succ fuel =>
        rw [changesFrom, ite_eq_right (by omega : ¬bm.width ≤ x)]
        simp only [hx, hv, he, decide_eq_true (by omega : x + 8 ≤ bm.width),
          beq_self_eq_true, Bool.and_self, ↓reduceIte]
        exact ih _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
    · rw [ite_eq_right he, ih _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)]
      exact (scanBits_eq bm y x _ hx (by omega) hv 8 0 fuel col acc rfl (by omega) (fun _ => he)).symm

private theorem rowEnd_le (bm : Bitmap) (y : Nat) (hy : y < bm.height) :
    y * bm.stride + bm.width / 8 ≤ bm.data.size := by
  rw [bm.size_eq]
  have h := Nat.mul_le_mul_right bm.stride hy
  rw [Nat.succ_mul, Nat.mul_comm bm.height] at h
  change _ ≤ bm.stride * bm.height
  have : bm.width / 8 ≤ bm.stride := by unfold Bitmap.stride Bitmap.strideOf; omega
  omega

/-- The changing elements of row `y` of `bm`: the increasing columns `x < width` whose pixel
differs from pixel `x − 1` (pixel `−1` white). Element `k` starts a black run iff `k` is
even. -/
def changesOf (bm : Bitmap) (y : Nat) : Array Nat :=
  if hy : y < bm.height then
    let n := bm.width / 8
    have hi := rowEnd_le bm y hy
    if hw : bm.data.size < USize.size ∧ bm.width < USize.size then
      let i := USize.ofNatLT (y * bm.stride) (by omega)
      scanWide bm y n i 0 (by simpa [i, n]) (by simp [i, n]; omega)
        (by simp [n]; omega) (bm.width + 1) false #[]
    else scanBytes bm y n (y * bm.stride) hi 0 (bm.width + 1) false #[]
  else changesFrom bm y (bm.width + 1) 0 false #[]

/-- The byte scan yields exactly the changes of the column scan, including rows
outside the bitmap and any partial last byte. -/
theorem changesOf_eq_changesFrom (bm : Bitmap) (y : Nat) :
    changesOf bm y = changesFrom bm y (bm.width + 1) 0 false #[] := by
  unfold changesOf
  split
  · rename_i hy
    simp only [scanWide_eq, USize.toNat_zero, USize.toNat_ofNatLT]
    split <;> exact scanBytes_eq bm y hy _ _ _ _ _ _ _ rfl (by omega) (by omega) rfl
  · rfl

/-- The first index `k ≥ start` with `C[k] > x`, or `C.size` (`fuel` bounds the steps). -/
def seekAbove (C : Array Nat) (x : Nat) : (fuel k : Nat) → Nat
  | 0, k => k
  | fuel + 1, k =>
    if h : k < C.size then (if C[k] ≤ x then seekAbove C x fuel (k + 1) else k) else k

-- A vertical mode usually advances by one change. Expose those two tests
-- to the caller before jumping to the general search.
@[inline] private def nearAbove (C : Array Nat) (x k : Nat) : Nat :=
  if h : k < C.size then
    if C[k] ≤ x then
      if h' : k + 1 < C.size then
        if C[k+1] ≤ x then seekAbove C x (C.size - 1) (k + 2) else k + 1
      else k + 1
    else k
  else k

private theorem nearAbove_eq (C : Array Nat) (x k : Nat) :
    nearAbove C x k = seekAbove C x (C.size + 1) k := by
  rw [nearAbove, seekAbove]
  split
  · rename_i hk
    split
    · have h : seekAbove C x C.size (k + 1) = seekAbove C x (C.size - 1 + 1) (k + 1) :=
        congrArg (fun f => seekAbove C x f (k + 1)) (by omega)
      rw [h, seekAbove]
    · rfl
  · rfl

/-- The first index `k` with `C[k] > x` (`C` increasing), or `C.size`. The search resumes
from `hint` when every element before it is `≤ x` (checked on `C[hint − 1]`), else from 0. -/
@[inline] def firstAbove (C : Array Nat) (x hint : Nat) : Nat :=
  let start :=
    if h : 0 < hint ∧ hint ≤ C.size then (if C[hint - 1] ≤ x then hint else 0) else 0
  nearAbove C x start

/-- The inlined search examines the same elements as the full loop. -/
theorem firstAbove_eq (C : Array Nat) (x hint : Nat) :
    firstAbove C x hint = seekAbove C x (C.size + 1)
      (if h : 0 < hint ∧ hint ≤ C.size then (if C[hint-1] ≤ x then hint else 0) else 0) :=
  nearAbove_eq C x _

/-- `b1` and `b2` on the reference row with changing elements `C` (the spec's `b1`, `b2`),
for `a0` (`start` = the imaginary position) of colour `black`, with `a0 < w` when not
`start`; and the index found by the search (the next `hint`). -/
@[inline] def refB1B2 (C : Array Nat) (w a0 : Nat) (start black : Bool) (hint : Nat) :
    Nat × Nat × Nat :=
  let k := if start then 0 else firstAbove C a0 hint
  let k1 := if k < C.size && ((k % 2 == 0) == black) then k + 1 else k
  let b1 := C.getD k1 w
  let b2 := if k1 < C.size then C.getD (k1 + 1) w else b1
  (b1, b2, k)

/-! ## Painting -/

/-- ORs `m` into byte `c` of row `y`. -/
@[inline] def orByte (bm : Bitmap) (y c : Nat) (m : UInt8) : Bitmap :=
  -- Share the bounds check, stride and absolute index between read and write.
  let s := (bm.width + 7) / 8
  { bm with
    data := if h : y < bm.height ∧ c < s then
      let i := y * s + c
      have hi : i < bm.data.size := by
        rw [bm.size_eq]; exact Bitmap.index_lt h.1 h.2
      bm.data.set i (bm.data[i] ||| m) hi
    else bm.data
    size_eq := by
      split
      · rw [Bitmap.byteArray_size_set]; exact bm.size_eq
      · exact bm.size_eq }

/-- Sets the `n` bytes of row `y` from byte `c` to `0xFF`. -/
def fillBytes (bm : Bitmap) (y : Nat) : (c n : Nat) → Bitmap
  | _, 0 => bm
  | c, n + 1 => fillBytes (bm.setByte y c 0xFF) y (c + 1) n

/-- Adjacent end bytes leave no interior to fill. -/
@[inline] def fillShort (bm : Bitmap) (y c0 c1 : Nat) : Bitmap :=
  if c1 = c0 + 1 then bm else fillBytes bm y (c0 + 1) (c1 - c0 - 1)

/-- The shortcut for adjacent bytes skips an empty loop. -/
theorem fillShort_eq (bm : Bitmap) (y c0 c1 : Nat) :
    fillShort bm y c0 c1 = fillBytes bm y (c0 + 1) (c1 - c0 - 1) := by
  unfold fillShort
  split
  · rw [show c1 - c0 - 1 = 0 by omega]; rfl
  · rfl

/-- Paints the pixels `[x0, x1)` of row `y` black (the spec's `paint`: nothing when
`x1 ≤ x0`, never past the width): a head mask, whole `0xFF` bytes, a tail mask. -/
@[inline] def paint (bm : Bitmap) (y x0 x1 : Nat) : Bitmap :=
  let x1 := min x1 bm.width
  if x1 ≤ x0 then bm
  else
    let c0 := x0 / 8
    let c1 := (x1 - 1) / 8
    let m0 : UInt8 := (0xFF : UInt8) >>> (x0 % 8).toUInt8
    let m1 : UInt8 := ((0xFF00 : UInt16) >>> ((x1 - 1) % 8 + 1).toUInt16).toUInt8
    if c0 == c1 then orByte bm y c0 (m0 &&& m1)
    else orByte (fillShort (orByte bm y c0 m0) y c0 c1) y c1 m1

/-! ## Rows -/

/-- Compute the signed vertical displacement directly on the magnitude.
V(0) is the most frequent mode and always returns the reference change. -/
@[inline] def target (w q : Nat) (d : Int) : Nat :=
  match d with
  | .ofNat k => if q + k ≤ w then q + k else q
  | .negSucc k => if k + 1 ≤ q then q - (k + 1) else q

/-- The split on the displacement preserves the T.6 clamping rule. -/
theorem target_eq (w q : Nat) (d : Int) : target w q d = Spec.Mmr.vTarget w q d := by
  cases d <;> simp [target, Spec.Mmr.vTarget]

@[noinline] private def slowLookup {α : Type} (kind : Nat) (t : @& CodeTable α)
    (data : ByteArray) (pos stop : Nat) (stage : Stage) (hs : stop ≤ data.size) (hp : pos ≤ 8 * stop) :=
  slowCode t kind ⟨data, pos, stop, stage, hs, hp⟩

-- Pass the reader fields directly to the next step for successful table lookups.
@[inline] private def withLookup {α : Type} (kind W : Nat) (t : @& CodeTable α)
    (data : ByteArray) (pos stop : Nat) (stage : Stage)
    (hs : stop ≤ data.size) (hp : pos ≤ 8 * stop)
    (next : α → (d : ByteArray) → (p s : Nat) → Stage → s ≤ d.size → p ≤ 8 * s →
      Except Error (Bitmap × BitReader)) : Except Error (Bitmap × BitReader) :=
  let i := peekPad ⟨data, pos, stop, stage, hs, hp⟩ W
  let slow := fun (_ : Unit) =>
    match slowLookup kind t data pos stop stage hs hp with
    | .error e => .error e
    | .ok (m, b) => next m b.data b.bpos b.stop b.stage b.stop_le b.bpos_le
  if hi : i < t.entries.size then
    match t.entries[i] with
    | some (m, n) =>
      if h : pos + n ≤ 8 * stop then next m data (pos + n) stop stage hs h else slow ()
    | none => slow ()
  else slow ()

/-- Passing the reader fields straight through a code lookup preserves errors,
code length, and the complete reader on both paths. -/
private theorem withLookup_eq {α : Type} (kind W : Nat) (t : CodeTable α) (ht : t.width = W) (b : BitReader)
    (next : α → (d : ByteArray) → (p s : Nat) → Stage → s ≤ d.size → p ≤ 8 * s →
      Except Error (Bitmap × BitReader)) :
    withLookup kind W t b.data b.bpos b.stop b.stage b.stop_le b.bpos_le next =
      match readCode t kind b with
      | .error e => .error e
      | .ok (m, z) => next m z.data z.bpos z.stop z.stage z.stop_le z.bpos_le := by
  cases b
  simp only [withLookup, slowLookup, readCode, ht]
  split
  · split
    · rename_i he
      rw [he]
      simp only
      split <;> rfl
    · rename_i he
      rw [he]
  · rfl

/-- Forward the reader fields straight to the continuation for the 12-bit mode
table. Only the slow path needs a reader record and a boxed lookup result. -/
@[inline] def withMode (t : @& CodeTable Mode) (data : ByteArray) (pos stop : Nat) (stage : Stage)
    (hs : stop ≤ data.size) (hp : pos ≤ 8 * stop)
    (next : Mode → (d : ByteArray) → (p s : Nat) → Stage → s ≤ d.size → p ≤ 8 * s →
      Except Error (Bitmap × BitReader)) : Except Error (Bitmap × BitReader) :=
  withLookup 1 12 t data pos stop stage hs hp next

/-- Passing the reader fields straight through a mode lookup preserves errors,
code length, and the complete reader on both paths. -/
theorem withMode_eq (t : CodeTable Mode) (ht : t.width = 12) (b : BitReader)
    (next : Mode → (d : ByteArray) → (p s : Nat) → Stage → s ≤ d.size → p ≤ 8 * s →
      Except Error (Bitmap × BitReader)) :
    withMode t b.data b.bpos b.stop b.stage b.stop_le b.bpos_le next =
      match readCode t 1 b with
      | .error e => .error e
      | .ok (m, z) => next m z.data z.bpos z.stop z.stage z.stop_le z.bpos_le := by
  rw [withMode, withLookup_eq 1 12 t ht b]
  cases readCode t 1 b <;> rfl

-- Only a make-up code needs a materialized reader and fuel for the suffix.
@[noinline] private def moreRun (black : Bool) (pos stop v : Nat)
    (d : ByteArray) (p s : Nat) (st : Stage) (hs : s ≤ d.size) (hp : p ≤ 8 * s) :=
  readRun black (8 * stop - pos) ⟨d, p, s, st, hs, hp⟩ v

/-- A terminating code goes straight to the next horizontal run or the row
loop. After a make-up code use the remaining fuel of the original reader. -/
@[inline] def withRun (black : Bool) (data : ByteArray) (pos stop : Nat) (stage : Stage)
    (hs : stop ≤ data.size) (hp : pos ≤ 8 * stop)
    (next : Nat → (d : ByteArray) → (p s : Nat) → Stage → s ≤ d.size → p ≤ 8 * s →
      Except Error (Bitmap × BitReader)) : Except Error (Bitmap × BitReader) :=
  withLookup 2 13 (runTable black) data pos stop stage hs hp fun v d p s st hs' hp' =>
    if v < 64 then next v d p s st hs' hp'
    else
      match moreRun black pos stop v d p s st hs' hp' with
      | .error e => .error e
      | .ok (r, z) => next r z.data z.bpos z.stop z.stage z.stop_le z.bpos_le

/-- Horizontal lookup preserves the full result of reading a run, including
the reader and errors from an incomplete or malformed run. -/
theorem withRun_eq (black : Bool) (b : BitReader)
    (next : Nat → (d : ByteArray) → (p s : Nat) → Stage → s ≤ d.size → p ≤ 8 * s →
      Except Error (Bitmap × BitReader)) :
    withRun black b.data b.bpos b.stop b.stage b.stop_le b.bpos_le next =
      match readRun black (b.bitsLeft + 1) b 0 with
      | .error e => .error e
      | .ok (r, z) => next r z.data z.bpos z.stop z.stage z.stop_le z.bpos_le := by
  have ht : (runTable black).width = 13 := by cases black <;> rfl
  rw [withRun, withLookup_eq 2 13 _ ht b, readRun]
  cases readCode (runTable black) 2 b with
  | error => rfl
  | ok pair =>
    obtain ⟨v, z⟩ := pair
    simp only [Nat.zero_add, moreRun, BitReader.bitsLeft]
    split <;> rfl

/-- Keep bit positions separate so vertical and pass modes can advance
without materializing a new reader. -/
def rowLoop (t : @& CodeTable Mode) (ht : t.width = 12) (w y : Nat) (C : Array Nat) :
    (fuel : Nat) → Bitmap → (data : ByteArray) → (pos stop : Nat) → Stage →
    stop ≤ data.size → pos ≤ 8 * stop → Nat → Bool → Bool → Nat →
    Except Error (Bitmap × BitReader)
  | 0, _, _, pos, _, _, _, _, _, _, _, _ => .error (Error.malformed .mmr (pos / 8) (a := 5))
  | fuel + 1, bm, data, pos, stop, stage, hs, hp, a0, start, black, hint =>
    if !start && w ≤ a0 then .ok (bm, ⟨data, pos, stop, stage, hs, hp⟩)
    else
      withMode t data pos stop stage hs hp fun m data pos' stop stage hs hp' =>
        match m with
        | .pass =>
          let (_, p, k) := refB1B2 C w a0 start black hint
          if !start && black then
            rowLoop t ht w y C fuel (paint bm y a0 p) data pos' stop stage hs hp' (max p a0) false true k
          else rowLoop t ht w y C fuel bm data pos' stop stage hs hp' p false black k
        | .vertical d =>
          let (q, _, k) := refB1B2 C w a0 start black hint
          let a1 := target w q d
          if !start && black then
            rowLoop t ht w y C fuel (paint bm y a0 a1) data pos' stop stage hs hp' (max a1 a0) false false k
          else rowLoop t ht w y C fuel bm data pos' stop stage hs hp' a1 false (!black) k
        | .horizontal =>
          withRun black data pos' stop stage hs hp' fun r1 d1 p1 s1 st1 hs1 hp1 =>
            withRun (!black) d1 p1 s1 st1 hs1 hp1 fun r2 d2 p2 s2 st2 hs2 hp2 =>
              let x0 := if start then 0 else a0
              let x1 := min (x0 + r1) w
              let x2 := min (x1 + r2) w
              let bm := if black then paint bm y x0 x1 else paint bm y x1 x2
              rowLoop t ht w y C fuel bm d2 p2 s2 st2 hs2 hp2 x2 false black hint
        | .extension _ => .error (Error.malformed .mmr (pos / 8) (a := 3))
        | .eol => .error (Error.malformed .mmr (pos / 8) (a := 4))

/-- Decodes the rest of row `y` (the spec's `decodeRow`) against the reference row with
changing elements `C`: mode codes until `a0` is a column `≥ w`. The state is the bitmap
(row `y` painted so far), `a0` with `start` (`true`: the imaginary position, the spec's
`none`), the colour `black` and the search hint. `fuel` bounds the number of mode codes. -/
def decodeRow (w y : Nat) (C : Array Nat) (fuel : Nat) (bm : Bitmap) (b : BitReader)
    (a0 : Nat) (start black : Bool) (hint : Nat) : Except Error (Bitmap × BitReader) :=
  rowLoop modeTable rfl w y C fuel bm b.data b.bpos b.stop b.stage b.stop_le b.bpos_le
    a0 start black hint

/-- Decodes `n` rows of width `w` from row `y` on (the spec's `decodeRows`), the first
against the reference row with changing elements `C`, each later one against the row
before it. -/
def decodeRows (w : Nat) : (n y : Nat) → Bitmap → Array Nat → BitReader →
    Except Error (Bitmap × BitReader)
  | 0, _, bm, _, b => .ok (bm, b)
  | n + 1, y, bm, C, b =>
    match decodeRow w y C (b.bitsLeft + 1) bm b 0 true false 0 with
    | .error e => .error e
    | .ok (bm, b) =>
      match n with
      | 0 => .ok (bm, b)
      | n + 1 => decodeRows w (n + 1) (y + 1) bm (changesOf bm y) b

/-! ## The region -/

/-- Consumes `EOFB` (`0x001001`, 24 bits) when the next 24 bits are exactly that. -/
def skipEofb (b : BitReader) : BitReader :=
  if h : b.bpos + 24 ≤ 8 * b.stop then
    if peekPad b 24 == 0x001001 then advance b 24 h else b
  else b

/-- **MMR decoding of a `w × h` bitmap** (T.88 6.2.6) from the reader's position: the size
is checked against `Limits` first (`checkBitmapSize`, stage `.mmr`), then `h` rows against
an all-white first reference row, an optional `EOFB`, and the reader is returned at the
next whole byte (stage kept). Errors as `Spec.Mmr.decode` on the remaining bits, with
offsets counted from the start of the buffer (see the module doc). For an unknown-length
region `h` is the trailing row count (7.2.7), read by the caller. -/
def decode (L : Limits) (w h : Nat) (r : Reader) : Except Error (Bitmap × Reader) :=
  match checkBitmapSize L w h .mmr r.pos with
  | .error e => .error e
  | .ok () =>
    match decodeRows w h 0 (Bitmap.alloc w h false) #[] (BitReader.ofReader r .mmr) with
    | .error e => .error e
    | .ok (bm, b) => .ok (bm, (skipEofb b).toReader r.stage)

/-- MMR with a required EOFB immediately after the last row (T.88 6.2.6).
Report a short marker as truncated and a wrong marker as malformed with detail 6,
both at the byte containing the start of the marker. Align only after the marker. -/
def decodeTerminated (L : Limits) (w h : Nat) (r : Reader) : Except Error (Bitmap × Reader) :=
  match checkBitmapSize L w h .mmr r.pos with
  | .error e => .error e
  | .ok () =>
    match decodeRows w h 0 (Bitmap.alloc w h false) #[] (BitReader.ofReader r .mmr) with
    | .error e => .error e
    | .ok (bm, b) =>
      if hlen : b.bpos + 24 ≤ 8 * b.stop then
        if peekPad b 24 == 0x001001 then .ok (bm, (advance b 24 hlen).toReader r.stage)
        else .error (Error.malformed .mmr (b.bpos / 8) (a := 6))
      else .error (Error.truncated .mmr (b.bpos / 8))

/-! ## Checks -/

#guard modeTable.entries.size == 4096 && whiteTable.entries.size == 8192 &&
  blackTable.entries.size == 8192
-- The 31 indices `00000001xxxx`, `0000000001xx`, … (no code) have no entry; every code is
-- found at its index.
#guard (modeTable.entries.toList.filter Option.isNone).length == 31
#guard Spec.Mmr.modeCodes.all fun e =>
  modeTable.entries[bitsToNat 0 e.1 * 2 ^ (12 - e.1.length)]? ==
    some (some (e.2, e.1.length))
#guard Spec.Mmr.whiteCodes.all fun e =>
  whiteTable.entries[bitsToNat 0 e.1 * 2 ^ (13 - e.1.length)]? ==
    some (some (e.2, e.1.length))
#guard Spec.Mmr.blackCodes.all fun e =>
  blackTable.entries[bitsToNat 0 e.1 * 2 ^ (13 - e.1.length)]? ==
    some (some (e.2, e.1.length))

/-- Decodes a `w × h` region from bytes and returns its rows as `0`/`1` strings, or the
error as (truncated?, offset, a). -/
private def run (w h : Nat) (l : List UInt8) :
    Option (List String × Nat) × Option (Bool × Nat × Nat) :=
  match decode Limits.default w h (Reader.ofByteArray (pack l)) with
  | .ok (bm, r) =>
    (some ((List.range h).map (fun y => String.ofList ((List.range w).map fun x =>
      if bm.get x y then '1' else '0')), r.pos), none)
  | .error e => (none, some (e.kind == .truncated, e.offset, e.a))

-- An all-white 8×2 region: one `V0` per row.
#guard run 8 2 [0b11000000] == (some (["00000000", "00000000"], 1), none)
-- `H` white 2 black 3, `V0`; row 2: three `V0`; row 3: `VR1`, `VL1`, `V0` (as in the spec).
-- bits: 001 0111 10 1 | 111 | 011 010 1  (+ padding)
#guard run 8 3 [0b00101111, 0b01111011, 0b01010000] ==
  (some (["00111000", "00111000", "00010000"], 3), none)
-- `EOFB` after the last row, then alignment: 1 000000000001 000000000001 0000000.
#guard run 8 1 [0x80, 0x08, 0x00, 0x80, 0xAA] == (some (["00000000"], 4), none)
-- Errors: truncated, extension (a = 3), EOFB inside the rows (a = 4), invalid mode (a = 1).
#guard run 8 2 [0x80] == (none, some (true, 0, 0))
#guard run 8 1 [0b00000011, 0b11000000] == (none, some (false, 0, 3))
#guard run 8 2 [0x80, 0x08, 0x00, 0x80] == (none, some (false, 0, 4))
#guard run 8 1 [0x00, 0x08] == (none, some (false, 0, 1))

end JBIG2.Mmr
