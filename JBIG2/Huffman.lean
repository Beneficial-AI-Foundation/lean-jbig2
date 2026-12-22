import JBIG2.Bytes
import JBIG2.Limits
import JBIG2.SegmentData
import JBIG2Spec.HuffmanTables

/-!
# Fast Huffman decoding and user code tables (T.88 Annex B; Plan.md §4 C4, §5.2, §6 item 8)

The table-driven Huffman decoder over the byte-backed `BitReader`, and the parser of code
table segments (type 53, T.88 7.4.13 and B.2). This module uses the specification's
table model, B.3 prefix assignment and fifteen standard tables (B.5). For the large
symbol-ID tables, `assignIndexCodes` emits the assigned codes by direct bit tests.
`assignIndexCodes_eq` proves that it agrees with `Spec.Huffman.assignCodes`.

## The lookup table (`FastTable`)

Built from a coded table `cs` (`Spec.Huffman.CodedTable`, the output of B.3):

* `width` `W = min (longest code) 12` (`maxWidth`); all standard tables have codes of at most
  9 bits, so for them every code is in the table.
* `entries`: `2^W` entries indexed by the next `W` bits (zero-padded past the end of the
  data, `BitReader.peekBitsPad`). The entry of an index is `some (line, n)` when the code of
  `line` (length `n ≤ W`) is the first `n` bits of the index, or `none`. The table is filled
  code by code over the index range `[v·2^(W−n), (v+1)·2^(W−n))` of each code `v` of length
  `1 ≤ n ≤ W`.
* **Proof fields**: `size_eq : entries.size = 2^W` (so the index, below `2^W`, never fails a
  bounds check) and `entries_ok`: every entry `some (l, n)` names a line of `cs` whose code
  has length `n ≤ W` and value `index / 2^(W−n)` (`EntryOK`).
* A direct miss falls back to a linear search against a zero-padded window.
  `window` is the longest code length capped at the B.3 limit of 255. This keeps
  symbol-ID tables with 13–15 bit codes in machine arithmetic. For each code,
  `nums` stores the line, length, value and divisor `2^(window − length)`.
  No code found → `malformed`.

Decoding (`FastTable.decode`): look up the next `W` bits; skip the code's length (`truncated`
when the code runs past the end); then the range bits of B.4 (`readValueR`): OOB → `none`,
otherwise `RANGELEN` bits as `HTOFFSET` and `RANGELOW ∓ HTOFFSET` (lower range line:
`RANGELOW − HTOFFSET`). Values are unbounded `Int`, as in the specification.

C4 (`JBIG2Spec/HuffmanEquiv.lean`, `c4_huffman_fast_eq`): for every table accepted by B.3 and
every reader, the fast decoder returns exactly what `Spec.Huffman.decode` returns on
`remBits` (value and remaining bits), and an error exactly when the specification returns
`none`.

## User tables (B.2, `parseCodeTable`)

After the 9-byte header (`parseCodeTableHeader`, task 1.5), the lines are read MSB first:
while `CURRANGELOW < HTHIGH`, a normal line `PREFLEN` (HTPS bits), `RANGELEN` (HTRS bits),
`RANGELOW = CURRANGELOW`, then `CURRANGELOW += 2^RANGELEN`; then the lower range line
(`PREFLEN`, `RANGELEN = 32`, `RANGELOW = HTLOW − 1`), the upper range line (`PREFLEN`, 32,
`HTHIGH`) and, if HTOOB, the OOB line (`PREFLEN`). Choices:

* The number of lines is checked against `Limits.maxHuffmanLines` **before** each line is
  added: the fixed lines (2 or 3) first, then the normal-line loop runs on a budget of
  `maxHuffmanLines − fixed` (structural recursion on the budget; it is also bounded by the
  data, each line consuming at least 2 bits). Excess → `limitExceeded .huffmanLines`.
* `HTLOW ≥ HTHIGH` is accepted (no normal lines), as the B.2 loop and hayro-jbig2 do;
  jbig2dec rejects it.
* Values are unbounded (`Int`): no 32-bit overflow check on `CURRANGELOW` (hayro rejects a
  last line reaching past `2³¹ − 1`; jbig2dec overflows). Running out of data is `truncated`
  (jbig2dec's check `boffset + HTPS >= bitlen` is off by one and rejects a table that ends
  exactly at the end of the data).
* B.3 rejecting the prefix lengths (over-subscribed, or a length above 255) → `malformed`
  (`a` = 53, `b` = 7) at the start of the lines.

The spec-level statement of what the parser returns (`parseUserLines_spec`: the table is
`userTable hd normals pl pu po` with a chain of normal lines starting at HTLOW and ending at
or past HTHIGH, and the consumed bits are exactly the fields of those lines) is in
`JBIG2Spec/HuffmanEquiv.lean`.
-/

namespace JBIG2.Huffman

open JBIG2.Spec.Huffman

/-! ## The lookup table -/

/-- The largest lookup width: tables have at most `2^12` entries. -/
def maxWidth : Nat := 12

/-- An entry of the lookup table for index `i` of width `w` is sound: `some (l, n)` names a
line `l` of `cs` whose code has length `n ≤ w` and value `i / 2^(w − n)` (the first `n` bits
of the index). -/
def EntryOK (cs : CodedTable) (w i : Nat) (e : Option (Line × Nat)) : Prop :=
  ∀ l n, e = some (l, n) →
    n ≤ w ∧ ∃ c, (l, c) ∈ cs ∧ c.length = n ∧ bitsToNat 0 c = i / 2 ^ (w - n)

/-- A power of two for table construction. Prefixes shorter than 64 bits fit
in one UInt64. Longer prefixes use unbounded arithmetic. -/
@[inline] def scale (n : Nat) : Nat :=
  if n < 64 then ((1 : UInt64) <<< n.toUInt64).toNat else 2 ^ n

/-- The machine-word scale and its fallback both calculate exactly 2^n. -/
theorem scale_eq (n : Nat) : scale n = 2 ^ n := by
  unfold scale
  split
  · rename_i h
    rw [UInt64.toNat_shiftLeft, UInt64.toNat_one, show n.toUInt64.toNat % 64 = n by simp; omega,
      Nat.one_shiftLeft, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) h)]
  · rfl

-- The symbol-ID table can contain thousands of codes. Test each bit directly
-- to avoid allocating a fresh power of two for every bit of every code.
private def emitCode (c : Nat) : Nat → List Bool
  | 0 => []
  | n + 1 => c.testBit n :: emitCode c n

private theorem emitCode_eq (c n : Nat) : emitCode c n = codeBits n c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [emitCode, ih, codeBits, Nat.testBit_eq_decide_div_mod_eq]
    congr 1

private def emitTable : List (Line × Option Nat) → Option CodedTable
  | [] => some []
  | (_, none) :: rest => emitTable rest
  | (l, some c) :: rest =>
    if l.prefLen ≤ maxPrefLen ∧ c < scale l.prefLen then
      (emitTable rest).map ((l, emitCode c l.prefLen) :: ·)
    else none

/-- B.3 code assignment for the run-length and symbol-ID tables of 7.4.3.1.7. -/
def assignIndexCodes (t : Table) : Option CodedTable :=
  emitTable (assignPrefixCodes t)

/-- Bit tests emit the same codes as the B.3 assignment, with identical rejection. -/
theorem assignIndexCodes_eq (t : Table) : assignIndexCodes t = assignCodes t := by
  suffices ∀ xs, emitTable xs = finish xs from this (assignPrefixCodes t)
  intro xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨l, _ | c⟩ := x
    · exact ih
    · simp only [emitTable, finish, scale_eq, emitCode_eq, ih]

/-- The slow search must see even the longest permitted code in the table. -/
def windowOf (cs : CodedTable) : Nat :=
  min (cs.foldl (fun m e => max m e.2.length) 0) maxPrefLen

/-- Line, length, code value and divisor for a zero-padded window of `w` bits. -/
def numOfAt (w : Nat) (e : Line × List Bool) : Line × Nat × Nat × Nat :=
  (e.1, e.2.length, bitsToNat 0 e.2, scale (w - e.2.length))

/-- Numeric key for the full 255-bit window. -/
def numOf := numOfAt maxPrefLen

/-- A lookup table built from a coded table, with its proof fields. -/
structure FastTable where
  /-- The coded table (B.3 output) this table decodes. -/
  codes : CodedTable
  /-- The lookup width `W`. -/
  width : Nat
  /-- `2^W` entries indexed by the next `W` bits. -/
  entries : Array (Option (Line × Nat))
  /-- The table has exactly `2^W` entries. -/
  size_eq : entries.size = 2 ^ width
  /-- Every entry is sound. -/
  entries_ok : ∀ i (h : i < entries.size), EntryOK codes width i entries[i]
  /-- Number of bits read on a direct miss. -/
  window : Nat
  /-- The cached length agrees with the coded table. -/
  window_eq : window = windowOf codes
  /-- The codes in numeric form, for the slow path. -/
  nums : List (Line × Nat × Nat × Nat)
  /-- All numeric keys use the same cached window. -/
  nums_eq : nums = codes.map (numOfAt window)

/-- The fallback window covers every code within the prefix limit. -/
theorem FastTable.fits_window (ft : FastTable) {e : Line × List Bool} (he : e ∈ ft.codes)
    (hlen : e.2.length ≤ maxPrefLen) : e.2.length ≤ ft.window := by
  rw [ft.window_eq, windowOf]
  refine Nat.le_min.mpr ⟨?_, hlen⟩
  suffices ∀ (cs : CodedTable) (a : Nat), e ∈ cs ∨ e.2.length ≤ a →
      e.2.length ≤ cs.foldl (fun m x => max m x.2.length) a from this ft.codes 0 (.inl he)
  intro cs
  induction cs with
  | nil => simp
  | cons x xs ih =>
    intro a ha
    simp only [List.mem_cons] at ha
    rw [List.foldl_cons]
    apply ih
    rcases ha with (rfl | hm) | hl
    · exact .inr (Nat.le_max_right ..)
    · exact .inl hm
    · exact .inr (Nat.le_trans hl (Nat.le_max_left ..))

/-- Writes `e` at the `k` indices from `j` (`setIfInBounds`). -/
def fillRange (e : Option (Line × Nat)) :
    Array (Option (Line × Nat)) → (j k : Nat) → Array (Option (Line × Nat))
  | arr, _, 0 => arr
  | arr, j, k + 1 => fillRange e (arr.setIfInBounds j e) (j + 1) k

/-- Adds one code to the table: a code of length `1 ≤ n ≤ w` and value `v` fills the indices
`[v·2^(w−n), (v+1)·2^(w−n))`. -/
def addCode (w : Nat) (arr : Array (Option (Line × Nat))) (x : Line × List Bool) :
    Array (Option (Line × Nat)) :=
  let n := x.2.length
  if 1 ≤ n ∧ n ≤ w then
    let s := scale (w - n)
    fillRange (some (x.1, n)) arr (bitsToNat 0 x.2 * s) s
  else arr

/-- The entries of the lookup table of width `w`. -/
def buildEntries (cs : CodedTable) (w : Nat) : Array (Option (Line × Nat)) :=
  cs.foldl (addCode w) (Array.replicate (2 ^ w) none)

/-- The lookup width of a coded table: the longest code, at most `maxWidth`. -/
def widthOf (cs : CodedTable) : Nat := min (cs.foldl (fun m e => max m e.2.length) 0) maxWidth

/-- `fillRange` keeps the size. -/
theorem size_fillRange (e : Option (Line × Nat)) :
    ∀ (k j : Nat) (arr : Array (Option (Line × Nat))), (fillRange e arr j k).size = arr.size := by
  intro k
  induction k with
  | zero => intro j arr; rfl
  | succ k ih => intro j arr; simp only [fillRange]; rw [ih]; simp

/-- The lookup table has `2^w` entries. -/
theorem size_buildEntries (cs : CodedTable) (w : Nat) : (buildEntries cs w).size = 2 ^ w := by
  unfold buildEntries
  suffices ∀ (l : CodedTable) (arr : Array (Option (Line × Nat))),
      (l.foldl (addCode w) arr).size = arr.size by rw [this]; simp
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
def AllOK (cs : CodedTable) (w : Nat) (arr : Array (Option (Line × Nat))) : Prop :=
  ∀ i (h : i < arr.size), EntryOK cs w i arr[i]

/-- Writing a sound entry keeps every entry sound. -/
theorem allOK_set {cs : CodedTable} {w : Nat} {arr : Array (Option (Line × Nat))}
    (h : AllOK cs w arr) (j : Nat) (e : Option (Line × Nat)) (he : EntryOK cs w j e) :
    AllOK cs w (arr.setIfInBounds j e) := by
  intro i hi
  rw [Array.getElem_setIfInBounds]
  split
  · subst_vars; exact he
  · exact h i (by simpa using hi)

/-- Filling a range with an entry sound on it keeps every entry sound. -/
theorem allOK_fillRange {cs : CodedTable} {w : Nat} (e : Option (Line × Nat)) :
    ∀ (k j : Nat) (arr : Array (Option (Line × Nat))), AllOK cs w arr →
      (∀ i, j ≤ i → i < j + k → EntryOK cs w i e) → AllOK cs w (fillRange e arr j k) := by
  intro k
  induction k with
  | zero => intro j arr h _; exact h
  | succ k ih =>
    intro j arr h he
    simp only [fillRange]
    exact ih (j + 1) _ (allOK_set h j e (he j (Nat.le_refl _) (by omega)))
      (fun i h1 h2 => he i (by omega) (by omega))

/-- Adding a code of the table keeps every entry sound. -/
theorem allOK_addCode {cs : CodedTable} {w : Nat} {arr : Array (Option (Line × Nat))}
    (h : AllOK cs w arr) (x : Line × List Bool) (hx : x ∈ cs) : AllOK cs w (addCode w arr x) := by
  simp only [addCode, scale_eq]
  split
  · rename_i hn
    apply allOK_fillRange _ _ _ _ h
    intro i h1 h2 l n he
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine ⟨hn.2, x.2, hx, rfl, ?_⟩
    have hp : 0 < 2 ^ (w - x.2.length) := Nat.pos_of_ne_zero (by simp)
    generalize 2 ^ (w - x.2.length) = s at hp h1 h2 ⊢
    generalize bitsToNat 0 x.2 = v at h1 h2 ⊢
    have h3 : v * s ≤ i := h1
    have h4 : i < (v + 1) * s := by rw [Nat.add_mul, Nat.one_mul]; exact h2
    exact (Nat.div_eq_of_lt_le h3 h4).symm
  · exact h

/-- Every entry of the built lookup table is sound. -/
theorem allOK_buildEntries (cs : CodedTable) (w : Nat) : AllOK cs w (buildEntries cs w) := by
  unfold buildEntries
  suffices ∀ (l : CodedTable), (∀ x ∈ l, x ∈ cs) → ∀ (arr : Array (Option (Line × Nat))),
      AllOK cs w arr → AllOK cs w (l.foldl (addCode w) arr) by
    apply this cs (fun _ h => h)
    intro i hi l n he
    simp at he
  intro l
  induction l with
  | nil => intro _ arr h; exact h
  | cons x l ih =>
    intro hl arr h
    simp only [List.foldl_cons]
    exact ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)) _
      (allOK_addCode h x (hl x (List.mem_cons_self ..)))

/-- The lookup table of a coded table. -/
def FastTable.ofCoded (cs : CodedTable) : FastTable :=
  let w := widthOf cs
  let win := windowOf cs
  { codes := cs
    width := w
    entries := buildEntries cs w
    size_eq := size_buildEntries cs _
    entries_ok := allOK_buildEntries cs _
    window := win
    window_eq := rfl
    nums := cs.map (numOfAt win)
    nums_eq := rfl }

/-- The lookup table of a table, after the code assignment of B.3 (`none` when B.3 rejects
the prefix lengths). -/
def FastTable.ofTable (t : Table) : Option FastTable := (assignCodes t).map FastTable.ofCoded

/-- The lookup tables of the fifteen standard tables (B.5), B.1 first; built once. -/
def standardFastTables : Array FastTable :=
  (standardTables.map fun t => FastTable.ofCoded ((assignCodes t).getD [])).toArray

/-- The lookup table of standard table B.`n` (`1 ≤ n ≤ 15`). -/
def standardFast (n : Nat) : Option FastTable := standardFastTables[n - 1]?

/-! ## Decoding -/

/-- A zero-padded lookahead of `k` bits is below `2^k`. -/
theorem peekBitsPad_lt (b : BitReader) (k : Nat) : b.peekBitsPad k < 2 ^ k := by
  rw [BitReader.peekBitsPad_eq]
  have := bitsToNat_lt ((b.remBits ++ List.replicate k false).take k)
  have hl : ((b.remBits ++ List.replicate k false).take k).length = k := by simp
  rw [hl] at this; exact this

/-- The range bits of B.4 after the code of line `l`: OOB → `none`; otherwise `RANGELEN` bits
as `HTOFFSET`, value `RANGELOW − HTOFFSET` (lower range line) or `RANGELOW + HTOFFSET`. -/
def readValueR (l : Line) (b : BitReader) : Except Error (Option Int × BitReader) :=
  if l.kind = .oob then .ok (none, b)
  else
    match b.readBits l.rangeLen with
    | .ok (off, b') =>
      .ok (some (if l.kind = .lower then l.rangeLow - (off : Int) else l.rangeLow + (off : Int)), b')
    | .error e => .error e

/-- After a code of length `n` naming line `l`: skip the code, then read the value. -/
@[inline] def finishHit (l : Line) (n : Nat) (b : BitReader) : Except Error (Option Int × BitReader) :=
  match b.skipBits n with
  | .ok b1 => readValueR l b1
  | .error e => .error e

/-- The slow path: the first code (of at most `maxPrefLen` bits) matching the padded
window `win`, by linear search. -/
@[inline] def slowFind (nums : List (Line × Nat × Nat × Nat)) (win : Nat) :
    Option (Line × Nat × Nat × Nat) :=
  nums.find? (fun x => decide (x.2.1 ≤ maxPrefLen) && win / x.2.2.2 == x.2.2.1)

/-- Decodes one value (B.4) with a lookup table: `none` = OOB, `some v` = the value `v`.
Errors: `truncated` when the data end inside a code or its range bits, `malformed` when no
code matches. -/
def FastTable.decode (ft : FastTable) (b : BitReader) : Except Error (Option Int × BitReader) :=
  let i := b.peekBitsPad ft.width
  have hi : i < ft.entries.size := by rw [ft.size_eq]; exact peekBitsPad_lt b _
  match ft.entries[i] with
  | some (l, n) => finishHit l n b
  | none =>
    match slowFind ft.nums (b.peekBitsPad ft.window) with
    | some x => finishHit x.1 x.2.1 b
    | none => .error (Error.malformed .huffman (b.bpos / 8))

/-- Decodes a value that may not be OOB (`malformed`, `a` = 1, on OOB). -/
def FastTable.decodeNoOOB (ft : FastTable) (b : BitReader) : Except Error (Int × BitReader) :=
  match ft.decode b with
  | .ok (some v, b') => .ok (v, b')
  | .ok (none, _) => .error (Error.malformed .huffman (b.bpos / 8) 1)
  | .error e => .error e

/-! ## User tables (B.2) -/

/-- B.2 step 5: the normal lines while `cur < high`, at most `budget` of them (beyond:
`limitExceeded .huffmanLines`, `a` = `maxLines + 1`, `b` = `maxLines`). Each line is
`PREFLEN` (`ps` bits), `RANGELEN` (`rs` bits), `RANGELOW = cur`. -/
def readNormalLines (maxLines ps rs : Nat) (high : Int) :
    (budget : Nat) → BitReader → Int → Except Error (List Line × BitReader)
  | budget, b, cur =>
    if high ≤ cur then .ok ([], b)
    else
      match budget with
      | 0 => .error (Error.limitExceeded .huffmanLines .huffman (b.bpos / 8) (maxLines + 1) maxLines)
      | k + 1 =>
        match b.readBits ps with
        | .error e => .error e
        | .ok (p, b1) =>
          match b1.readBits rs with
          | .error e => .error e
          | .ok (r, b2) =>
            match readNormalLines maxLines ps rs high k b2 (cur + 2 ^ r) with
            | .error e => .error e
            | .ok (rest, b3) => .ok (⟨p, r, cur, .normal⟩ :: rest, b3)

/-- The table of a code table segment from its parts: the normal lines, then the lower range
line (`PREFLEN = pl`, 32, `HTLOW − 1`), the upper range line (`pu`, 32, `HTHIGH`) and, when
HTOOB, the OOB line (`po`). -/
def userTable (hd : CodeTableHeader) (normals : List Line) (pl pu po : Nat) : Table :=
  normals ++ [⟨pl, 32, hd.low - 1, .lower⟩, ⟨pu, 32, hd.high, .upper⟩] ++
    (if hd.oob then [⟨po, 0, 0, .oob⟩] else [])

/-- B.2 steps 4–10: the table lines of a code table segment, read from `b` after the header
`hd`, with the line count checked against `L.maxHuffmanLines` before each line is added. -/
def parseUserLines (L : Limits) (hd : CodeTableHeader) (b : BitReader) :
    Except Error (Table × BitReader) :=
  let fixed := 2 + hd.oob.toNat
  if fixed ≤ L.maxHuffmanLines then
    match readNormalLines L.maxHuffmanLines hd.prefixSize hd.rangeSize hd.high
        (L.maxHuffmanLines - fixed) b hd.low with
    | .error e => .error e
    | .ok (normals, b1) =>
      match b1.readBits hd.prefixSize with
      | .error e => .error e
      | .ok (pl, b2) =>
        match b2.readBits hd.prefixSize with
        | .error e => .error e
        | .ok (pu, b3) =>
          if hd.oob then
            match b3.readBits hd.prefixSize with
            | .error e => .error e
            | .ok (po, b4) => .ok (userTable hd normals pl pu po, b4)
          else .ok (userTable hd normals pl pu 0, b3)
  else .error (Error.limitExceeded .huffmanLines .huffman (b.bpos / 8) fixed L.maxHuffmanLines)

/-- Parses the data of a code table segment (T.88 7.4.13, B.2): header, lines, code
assignment (B.3), lookup table. Returns the table, its lookup table and the reader after the
lines (at the next whole byte). -/
def parseCodeTable (L : Limits) (r : Reader) : Except Error (Table × FastTable × Reader) :=
  match parseCodeTableHeader r with
  | .error e => .error e
  | .ok (hd, r1) =>
    let b := BitReader.ofReader r1 .huffman
    match parseUserLines L hd b with
    | .error e => .error e
    | .ok (t, b') =>
      match assignCodes t with
      | none => .error (Error.malformed .huffman r1.pos 53 7)
      | some cs => .ok (t, FastTable.ofCoded cs, b'.toReader r.stage)

/-! ## Checks -/

/-- Decodes a sequence of values, one per table. -/
def decodeSeqR : List FastTable → BitReader → Except Error (List (Option Int))
  | [], _ => .ok []
  | t :: ts, b =>
    match t.decode b with
    | .ok (v, b') => (decodeSeqR ts b').map (v :: ·)
    | .error e => .error e

/-- jbig2dec's self-test stream `E9 CB F4 00` with B.4, B.2, B.2, B.1. -/
def selfTest : Option (List (Option Int)) := do
  let t4 ← standardFast 4
  let t2 ← standardFast 2
  let t1 ← standardFast 1
  (decodeSeqR [t4, t2, t2, t1]
    (BitReader.ofByteArray (ByteArray.mk #[0xE9, 0xCB, 0xF4, 0x00]))).toOption

-- The self-test decodes to 8, 5, OOB, 8.
#guard selfTest == some [some 8, some 5, none, some 8]

#guard standardFastTables.size == 15
#guard standardFastTables.toList.map (·.width) == [3, 6, 8, 5, 7, 6, 5, 9, 9, 8, 7, 8, 7, 3, 7]

end JBIG2.Huffman
