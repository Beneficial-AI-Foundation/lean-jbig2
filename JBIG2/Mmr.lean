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
| `vTarget`                        | `Spec.Mmr.vTarget` itself                              |
| `paint`                          | `paint` (byte-level fills of the packed row)           |
| `passStep`/`verticalStep`/`horizontalStep` | the three branches of `decodeRow`            |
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
reference row scanned by bytes. Loop state is passed as separate arguments, not a record.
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

/-- The changing elements of row `y` of `bm`: the increasing columns `x < width` whose pixel
differs from pixel `x − 1` (pixel `−1` white). Element `k` starts a black run iff `k` is
even. -/
def changesOf (bm : Bitmap) (y : Nat) : Array Nat :=
  changesFrom bm y (bm.width + 1) 0 false #[]

/-- The first index `k ≥ start` with `C[k] > x`, or `C.size` (`fuel` bounds the steps). -/
def seekAbove (C : Array Nat) (x : Nat) : (fuel k : Nat) → Nat
  | 0, k => k
  | fuel + 1, k =>
    if h : k < C.size then (if C[k] ≤ x then seekAbove C x fuel (k + 1) else k) else k

/-- The first index `k` with `C[k] > x` (`C` increasing), or `C.size`. The search resumes
from `hint` when every element before it is `≤ x` (checked on `C[hint − 1]`), else from 0. -/
@[inline] def firstAbove (C : Array Nat) (x hint : Nat) : Nat :=
  let start :=
    if h : 0 < hint ∧ hint ≤ C.size then (if C[hint - 1] ≤ x then hint else 0) else 0
  seekAbove C x (C.size + 1) start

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
  bm.setByte y c (bm.rowByte y c ||| m)

/-- Sets the `n` bytes of row `y` from byte `c` to `0xFF`. -/
def fillBytes (bm : Bitmap) (y : Nat) : (c n : Nat) → Bitmap
  | _, 0 => bm
  | c, n + 1 => fillBytes (bm.setByte y c 0xFF) y (c + 1) n

/-- Paints the pixels `[x0, x1)` of row `y` black (the spec's `paint`: nothing when
`x1 ≤ x0`, never past the width): a head mask, whole `0xFF` bytes, a tail mask. -/
def paint (bm : Bitmap) (y x0 x1 : Nat) : Bitmap :=
  let x1 := min x1 bm.width
  if x1 ≤ x0 then bm
  else
    let c0 := x0 / 8
    let c1 := (x1 - 1) / 8
    let m0 : UInt8 := (0xFF : UInt8) >>> (x0 % 8).toUInt8
    let m1 : UInt8 := ((0xFF00 : UInt16) >>> ((x1 - 1) % 8 + 1).toUInt16).toUInt8
    if c0 == c1 then orByte bm y c0 (m0 &&& m1)
    else orByte (fillBytes (orByte bm y c0 m0) y (c0 + 1) (c1 - c0 - 1)) y c1 m1

/-! ## Rows -/

/-- Decodes the rest of row `y` (the spec's `decodeRow`) against the reference row with
changing elements `C`: mode codes until `a0` is a column `≥ w`. The state is the bitmap
(row `y` painted so far), `a0` with `start` (`true`: the imaginary position, the spec's
`none`), the colour `black` and the search hint. `fuel` bounds the number of mode codes. -/
def decodeRow (w y : Nat) (C : Array Nat) :
    (fuel : Nat) → Bitmap → BitReader → (a0 : Nat) → (start black : Bool) → (hint : Nat) →
      Except Error (Bitmap × BitReader)
  | 0, _, b, _, _, _, _ => .error (Error.malformed .mmr (b.bpos / 8) (a := 5))
  | fuel + 1, bm, b, a0, start, black, hint =>
    if !start && w ≤ a0 then .ok (bm, b)
    else
      match readCode modeTable 1 b with
      | .error e => .error e
      | .ok (m, b') =>
        match m with
        | .pass =>
          let (_, p, k) := refB1B2 C w a0 start black hint
          if !start && black then
            decodeRow w y C fuel (paint bm y a0 p) b' (max p a0) false true k
          else decodeRow w y C fuel bm b' p false black k
        | .vertical d =>
          let (q, _, k) := refB1B2 C w a0 start black hint
          let a1 := Spec.Mmr.vTarget w q d
          if !start && black then
            decodeRow w y C fuel (paint bm y a0 a1) b' (max a1 a0) false false k
          else decodeRow w y C fuel bm b' a1 false (!black) k
        | .horizontal =>
          match readRun black (b'.bitsLeft + 1) b' 0 with
          | .error e => .error e
          | .ok (r1, b1) =>
            match readRun (!black) (b1.bitsLeft + 1) b1 0 with
            | .error e => .error e
            | .ok (r2, b2) =>
              let x0 := if start then 0 else a0
              let x1 := min (x0 + r1) w
              let x2 := min (x1 + r2) w
              let bm := if black then paint bm y x0 x1 else paint bm y x1 x2
              decodeRow w y C fuel bm b2 x2 false black hint
        | .extension _ => .error (Error.malformed .mmr (b.bpos / 8) (a := 3))
        | .eol => .error (Error.malformed .mmr (b.bpos / 8) (a := 4))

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
