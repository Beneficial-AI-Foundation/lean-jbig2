import JBIG2.Error
import JBIG2.Bytes
import JBIG2Spec.Bitmap
import JBIG2Spec.MmrTables

/-!
# MMR decoding specification (Plan.md §4 C7, §5.2 "MMR"; T.88 6.2.6; ITU-T T.6)

A bit-by-bit decoder for MMR-coded bitmaps (T.6 two-dimensional coding with JBIG2's
rules), stated over a plain bit list (`List Bool`, first bit transmitted first) so that
it composes with `JBIG2.bitsOf`/`BitList` (`JBIG2/Bytes.lean`): the fast decoder (3.8) is
proved equal to `decode` on `bitsOf data`, and the reference encoder (3.7b) is proved to
be inverted by it (C7). The code tables are data in `JBIG2Spec/MmrTables.lean`.

## The coding (T.6 §2.2, T.4 §4.2.1.3)

Each row (the *coding line*) is coded against the row above it (the *reference line*);
the reference line of the first row is an imaginary all-white row. A *changing element*
is a pixel whose colour differs from the pixel before it; the pixel before column 0 is
an imaginary white one. Positions on the coding line:

* `a0` — the reference element; at the start of a row an imaginary position before
  column 0 (`none` here), later a column (`some x`); its colour (`RowState.black`) starts
  white and changes after every vertical-mode code;
* `b1` — the first changing element on the reference line to the right of `a0` whose
  colour is the opposite of `a0`'s (`b1`); `b2` — the next changing element after `b1`
  (`nextChange ref w (some b1)`); when there is none, the position is `w`.

One mode code is read at a time (`modeCodes`):

* **pass** `P`: the pixels from `a0` to `b2` keep `a0`'s colour, `a0 := b2`;
* **horizontal** `H`: two run lengths follow, the first of `a0`'s colour and the second
  of the other colour (each: make-up codes, then one terminating code); `a1 = a0 + r1`,
  `a2 = a1 + r2`, `a0 := a2` (from the imaginary start, `a0` counts as column 0);
* **vertical** `V(d)`, `-3 ≤ d ≤ 3`: `a1 = b1 + d`, the pixels from `a0` to `a1` keep
  `a0`'s colour, `a0 := a1` and the colour changes.

The row is complete when `a0` is a column `≥ w`.

## JBIG2's rules (T.88 6.2.6) and the choices made here

* **Fixed row count.** Exactly `h` rows are decoded (GBH); there are no end-of-line
  codes: `EOL` where a mode code is expected is an error.
* **End of block.** After the last row, `decode` consumes an optional 24-bit `EOFB`
  (`000000000001000000000001`). For an unknown-length generic region or a grey-scale
  bit plane, `decodeTerminated` requires that marker before byte alignment. The separate
  `00 00` delimiter and row count of an unknown-length region belong to the segment parser.
* **Byte alignment.** The coded data starts at a byte boundary (a generic region's data, a
  symbol dictionary's collective bitmap, a grey-scale bit plane), so `decode` assumes the
  bit list starts at one too: after the rows (and `EOFB`), the bits up to the next byte
  boundary, counted from the start of the list, are skipped and the rest is returned
  (`align`). Their values are not checked. `decodeRows` returns the bits before `EOFB`
  and alignment.
* **Strictness** (the spec refuses rather than guesses; 7.4 decides tolerances):
  * an invalid code — a mode or run-length code that is not in its table — is
    `malformed` (detail `a = 1` mode, `a = 2` run length); a two-dimensional extension
    code (uncompressed mode and the rest) is `malformed` with `a = 3`; `EOL`/`EOFB`
    before the `h`-th row is complete is `malformed` with `a = 4`;
  * running out of bits inside the rows is `truncated`. Offsets are byte offsets from the
    start of the list (`(consumed bits) / 8`).

  jbig2dec (`jbig2_decode_generic_mmr` and `jbig2_decode_mmr_line`) is lenient in all
  these cases: an unrecognised mode code, `EOFB` or the end of the data ends the current
  row and leaves every remaining row white; an invalid run-length code is an error. hayro
  (strict) errors as here; hayro-jbig2's `lenient_mmr_rows_missing` stream exercises the
  difference.
* **Positions beyond the row.** Run lengths and vertical offsets that would move past the
  row are clamped **as jbig2dec does**, which is not the same in every mode:
  `H`: `a1 := min (a0 + r1) w`, `a2 := min (a1 + r2) w`; `VR(k)`: `a1 := b1 + k` only if
  `b1 + k ≤ w`, else `a1 := b1`; `VL(k)`: `a1 := b1 - k` only if `k ≤ b1`, else
  `a1 := b1`. When `a0` is black and `a1 < a0` (possible after `VL`), nothing is painted
  and `a0` stays; when `a0` is white, `a0 := a1` even when that moves left. hayro (strict)
  rejects all of these, MuPDF/safe-pdf clamp to `w` / `0`; these cases never arise in
  data from a conforming encoder (and not from 3.7b's), so the choice only matters for
  differential tests on malformed data.
* **Width 0.** A row is complete once `a0` is a column `≥ w`, so even a row of width 0
  consumes one mode code (as in jbig2dec's loop).

Pixels are painted by OR into a row that starts white, as jbig2dec's `jbig2_set_bits`
does; only black runs are painted. `b1`/`b2` are found as jbig2dec's
`jbig2_find_changing_element` and `jbig2_find_changing_element_of_color` find them
(`nextChange`, `b1`), on the reference row as decoded.

## Reuse and sources

safe-pdf's CCITT decoder (`Beneficial-AI-Foundation/safe-pdf@b43a667`,
`SafePdf/Quarantine/CCITT.lean`, a MuPDF port) was read for the mode logic: its
`findChangingColor` / pass / vertical structure is the same as jbig2dec's, and its
clamping differs as noted above. Nothing was copied verbatim; the decoder here is a
literal reading of jbig2dec `jbig2_mmr.c` at `27817ffbb6aa4ba9d3ef4601538c1f83a74de5b9`
with T.6's names, cross-read with hayro-ccitt `src/context.rs`/`src/group4.rs`
(`LaurenzV/hayro@82b252bc7431a7ba9e196620ae2a278d33e8905d`). **Caveat:** neither T.6
nor T.88 was read (`docs/standard.md` §1); every rule above is from those decoders and is
to be re-checked against the text.

## Loops

Every loop runs on explicit fuel: a row on `bits.length + 1` iterations (each mode code
consumes at least one bit, so the fuel is never exhausted), a run length on
`bits.length + 1` codes (each code has at least two bits), and the rows by structural
recursion on `h`.
-/

namespace JBIG2.Spec.Mmr

open JBIG2

/-! ## Reading codes -/

/-- The byte offset of the first unread bit: `total` is the length of the whole input. -/
def offsetOf (total : Nat) (bits : List Bool) : Nat := (total - bits.length) / 8

/-- Reads one code of table `t` from the head of `bits`: its value and the bits after it.
When no code matches, the error is `truncated` if `bits` is a proper prefix of some code
(the data ended inside a code), else `malformed` with detail `a = kind`. -/
def readCode {α : Type} (t : List (List Bool × α)) (kind total : Nat) (bits : List Bool) :
    Except Error (α × List Bool) :=
  match lookup t bits with
  | some r => .ok r
  | none =>
    if t.any (fun e => decide (bits <+: e.1)) then
      .error (Error.truncated .mmr (offsetOf total bits))
    else .error (Error.malformed .mmr (offsetOf total bits) (a := kind))

/-- Reads one run length of colour `black`: make-up codes (values ≥ 64) until a
terminating code (value < 64); the length is the sum. `fuel` bounds the number of codes. -/
def readRun (black : Bool) (total : Nat) : (fuel : Nat) → List Bool →
    Except Error (Nat × List Bool)
  | 0, bits => .error (Error.malformed .mmr (offsetOf total bits) (a := 5))
  | fuel + 1, bits =>
    match readCode (runCodes black) 2 total bits with
    | .error e => .error e
    | .ok (v, rest) =>
      if v < 64 then .ok (v, rest)
      else
        match readRun black total fuel rest with
        | .error e => .error e
        | .ok (r, rest') => .ok (v + r, rest')

/-! ## The reference line -/

/-- The index of the first element of `l` that differs from `a`, or `l.length`. -/
def firstDiff (a : Bool) : List Bool → Nat
  | [] => 0
  | b :: l => if b = a then firstDiff a l + 1 else 0

/-- Pixel `x` of a row; white (`false`) past its end. -/
def pixel (row : List Bool) (x : Nat) : Bool := row.getD x false

/-- The first changing element of `ref` (width `w`) after position `x` (jbig2dec
`jbig2_find_changing_element`): from the imaginary start (`none`), the first black pixel;
from a column `x < w`, the first pixel after `x` whose colour differs from pixel `x`; `w`
when there is none. From a column `x ≥ w` the result is `x`. -/
def nextChange (ref : List Bool) (w : Nat) : Option Nat → Nat
  | none => firstDiff false (ref.take w)
  | some x =>
    if x < w then x + 1 + firstDiff (pixel ref x) ((ref.take w).drop (x + 1)) else x

/-- `b1`: the first changing element of `ref` after `a0` whose colour is the opposite of
`a0`'s colour `black` (jbig2dec `jbig2_find_changing_element_of_color`, with colour
`!black`): the next changing element, or the one after it if that has `a0`'s colour. -/
def b1 (ref : List Bool) (w : Nat) (a0 : Option Nat) (black : Bool) : Nat :=
  let x := nextChange ref w a0
  if x < w ∧ pixel ref x = black then nextChange ref w (some x) else x

/-- `b2`: the first changing element of `ref` after `b1`. -/
def b2 (ref : List Bool) (w : Nat) (a0 : Option Nat) (black : Bool) : Nat :=
  nextChange ref w (some (b1 ref w a0 black))

/-- `a1` for the vertical mode `V(d)` with jbig2dec's clamping: `b1 + d` when it lies in
`[0, w]`, else `b1`. -/
def vTarget (w b : Nat) (d : Int) : Nat :=
  if 0 ≤ d then (if b + d.toNat ≤ w then b + d.toNat else b)
  else (if d.natAbs ≤ b then b - d.natAbs else b)

/-! ## One row -/

/-- Paints the pixels `[x0, x1)` of a row black (nothing when `x1 ≤ x0`; never past the
row's length). -/
def paint (row : List Bool) (x0 x1 : Nat) : List Bool :=
  row.mapIdx fun i p => p || (decide (x0 ≤ i) && decide (i < x1))

/-- The state while a row is decoded. -/
structure RowState where
  /-- The row so far (`w` pixels; black runs painted in). -/
  row : List Bool
  /-- `a0`: `none` at the imaginary start of the row, else a column. -/
  a0 : Option Nat
  /-- The colour of `a0` (`true` = black). -/
  black : Bool
  deriving Repr, DecidableEq

/-- The state at the start of a row of width `w`: all white, `a0` imaginary, white. -/
def RowState.start (w : Nat) : RowState := ⟨List.replicate w false, none, false⟩

/-- The row is complete: `a0` is a column `≥ w`. -/
def rowDone (w : Nat) : Option Nat → Bool
  | none => false
  | some x => decide (w ≤ x)

/-- The pass mode: `a0`'s colour up to `b2`, `a0 := b2`. When `a0` is black the pixels
`[a0, b2)` are painted (and `a0` never moves left: jbig2dec's clamp). -/
def passStep (ref : List Bool) (w : Nat) (st : RowState) : RowState :=
  let p := b2 ref w st.a0 st.black
  match st.a0, st.black with
  | some x, true => { st with row := paint st.row x p, a0 := some (max p x) }
  | _, _ => { st with a0 := some p }

/-- The vertical mode `V(d)`: `a0`'s colour up to `a1 = vTarget w b1 d`, `a0 := a1`, the
colour changes. When `a0` is black the pixels `[a0, a1)` are painted and `a0` never moves
left (jbig2dec's clamp); when it is white `a0 := a1` unconditionally. -/
def verticalStep (ref : List Bool) (w : Nat) (d : Int) (st : RowState) : RowState :=
  let a1 := vTarget w (b1 ref w st.a0 st.black) d
  match st.a0, st.black with
  | some x, true => ⟨paint st.row x a1, some (max a1 x), false⟩
  | _, b => ⟨st.row, some a1, !b⟩

/-- The horizontal mode with run lengths `r1` (`a0`'s colour) and `r2` (the other one):
`a1 = min (a0 + r1) w`, `a2 = min (a1 + r2) w`, the black one of the two runs is painted,
`a0 := a2`, the colour stays. From the imaginary start `a0` counts as 0. -/
def horizontalStep (w r1 r2 : Nat) (st : RowState) : RowState :=
  let a0 := st.a0.getD 0
  let a1 := min (a0 + r1) w
  let a2 := min (a1 + r2) w
  { st with row := if st.black then paint st.row a0 a1 else paint st.row a1 a2,
            a0 := some a2 }

/-- Decodes the rest of one row against the reference row `ref`: mode codes until the row
is complete. Returns the row and the bits after it. `total` is the length of the whole
input (for error offsets); `fuel` bounds the number of mode codes. -/
def decodeRow (w total : Nat) (ref : List Bool) :
    (fuel : Nat) → RowState → List Bool → Except Error (List Bool × List Bool)
  | 0, _, bits => .error (Error.malformed .mmr (offsetOf total bits) (a := 5))
  | fuel + 1, st, bits =>
    if rowDone w st.a0 then .ok (st.row, bits)
    else
      match readCode modeCodes 1 total bits with
      | .error e => .error e
      | .ok (m, rest) =>
        match m with
        | .pass => decodeRow w total ref fuel (passStep ref w st) rest
        | .vertical d => decodeRow w total ref fuel (verticalStep ref w d st) rest
        | .horizontal =>
          match readRun st.black total (rest.length + 1) rest with
          | .error e => .error e
          | .ok (r1, rest1) =>
            match readRun (!st.black) total (rest1.length + 1) rest1 with
            | .error e => .error e
            | .ok (r2, rest2) => decodeRow w total ref fuel (horizontalStep w r1 r2 st) rest2
        | .extension _ => .error (Error.malformed .mmr (offsetOf total bits) (a := 3))
        | .eol => .error (Error.malformed .mmr (offsetOf total bits) (a := 4))

/-- Decodes `n` rows of width `w`, the first against the reference row `ref`, each later
one against the row before it. Returns the rows and the bits after the last one. -/
def decodeRows (w total : Nat) :
    (n : Nat) → (ref : List Bool) → List Bool → Except Error (List (List Bool) × List Bool)
  | 0, _, bits => .ok ([], bits)
  | n + 1, ref, bits =>
    match decodeRow w total ref (bits.length + 1) (RowState.start w) bits with
    | .error e => .error e
    | .ok (row, rest) =>
      match decodeRows w total n row rest with
      | .error e => .error e
      | .ok (rows, rest') => .ok (row :: rows, rest')

/-! ## The region -/

/-- Skips the bits up to the next byte boundary, counted from the start of an input of
`total` bits of which `rest` are left. -/
def align (total : Nat) (rest : List Bool) : List Bool :=
  rest.drop ((8 - (total - rest.length) % 8) % 8)

/-- Consumes `EOFB` when `bits` starts with it. -/
def skipEofb (bits : List Bool) : List Bool :=
  if eofbCode <+: bits then bits.drop eofbCode.length else bits

/-- **MMR decoding of a `w × h` bitmap** (T.88 6.2.6) from a bit list that starts at a
byte boundary: `h` rows against an all-white first reference row, then an optional
`EOFB`, then alignment to the next byte boundary. Returns the bitmap (1 = black) and the
bits after it. See the module doc for the rules and the error cases. -/
def decode (w h : Nat) (bits : List Bool) : Except Error (Bitmap × List Bool) :=
  match decodeRows w bits.length h (List.replicate w false) bits with
  | .error e => .error e
  | .ok (rows, rest) => .ok (⟨w, h, rows⟩, align bits.length (skipEofb rest))

/-- As `decode`, requiring EOFB immediately after the rows. Fewer than 24 bits there
give a truncation error, a different 24-bit value gives malformed detail 6. -/
def decodeTerminated (w h : Nat) (bits : List Bool) : Except Error (Bitmap × List Bool) :=
  match decodeRows w bits.length h (List.replicate w false) bits with
  | .error e => .error e
  | .ok (rows, rest) =>
    if 24 ≤ rest.length then
      if eofbCode <+: rest then .ok (⟨w, h, rows⟩, align bits.length (rest.drop 24))
      else .error (Error.malformed .mmr (offsetOf bits.length rest) (a := 6))
    else .error (Error.truncated .mmr (offsetOf bits.length rest))

/-- Requiring the marker preserves the optional decoder's successful result. -/
theorem decodeTerminated_decode {w h : Nat} {bits : List Bool} {x : Bitmap × List Bool}
    (hx : decodeTerminated w h bits = .ok x) : decode w h bits = .ok x := by
  unfold decodeTerminated at hx
  unfold decode
  split at hx <;> try contradiction
  split at hx <;> try contradiction
  split at hx <;> try contradiction
  simp_all only [skipEofb, ↓reduceIte]
  exact hx

/-- MMR decoding from bytes (`bitsOfList`, most significant bit first). -/
def decodeBytes (w h : Nat) (data : List UInt8) : Except Error (Bitmap × List Bool) :=
  decode w h (bitsOfList data)

/-! ## Well-formedness of the result -/

/-- Painting keeps the row's length. -/
theorem length_paint (row : List Bool) (x0 x1 : Nat) : (paint row x0 x1).length = row.length :=
  List.length_mapIdx

/-- A decoded row has the length of the row it started from. -/
theorem decodeRow_length {w total : Nat} {ref : List Bool} :
    ∀ {fuel : Nat} {st : RowState} {bits row rest : List Bool},
      decodeRow w total ref fuel st bits = .ok (row, rest) → row.length = st.row.length := by
  intro fuel
  induction fuel with
  | zero => intro st bits row rest h; simp [decodeRow] at h
  | succ fuel ih =>
    intro st bits row rest h
    simp only [decodeRow] at h
    split at h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.1]
    · split at h
      · simp at h
      · split at h
        · rw [ih h]; simp only [passStep]; split <;> simp [length_paint]
        · rw [ih h]; simp only [verticalStep]; split <;> simp [length_paint]
        · split at h
          · simp at h
          · split at h
            · simp at h
            · rw [ih h]; simp only [horizontalStep]; split <;> simp [length_paint]
        · simp at h
        · simp at h

/-- Decoded rows: `n` rows of `w` pixels. -/
theorem decodeRows_wf {w total : Nat} :
    ∀ {n : Nat} {ref bits : List Bool} {rows : List (List Bool)} {rest : List Bool},
      decodeRows w total n ref bits = .ok (rows, rest) →
        rows.length = n ∧ ∀ r ∈ rows, r.length = w := by
  intro n
  induction n with
  | zero => intro ref bits rows rest h; simp only [decodeRows, Except.ok.injEq,
      Prod.mk.injEq] at h; rw [← h.1]; simp
  | succ n ih =>
    intro ref bits rows rest h
    simp only [decodeRows] at h
    split at h
    · simp at h
    · rename_i row rest0 hrow
      split at h
      · simp at h
      · rename_i rows' rest' hrows
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rw [← h.1]
        have hl := decodeRow_length hrow
        simp only [RowState.start, List.length_replicate] at hl
        obtain ⟨h1, h2⟩ := ih hrows
        refine ⟨by simp [h1], ?_⟩
        intro r hr
        rcases List.mem_cons.mp hr with e | e
        · rw [e, hl]
        · exact h2 r e

/-- A decoded bitmap is well formed: `h` rows of `w` pixels. -/
theorem decode_wf {w h : Nat} {bits : List Bool} {b : Bitmap} {rest : List Bool}
    (hd : decode w h bits = .ok (b, rest)) : b.WF ∧ b.width = w ∧ b.height = h := by
  simp only [decode] at hd
  split at hd
  · simp at hd
  · rename_i rows rest0 hrows
    simp only [Except.ok.injEq, Prod.mk.injEq] at hd
    rw [← hd.1]
    obtain ⟨h1, h2⟩ := decodeRows_wf hrows
    exact ⟨⟨h1, h2⟩, rfl, rfl⟩

/-! ## Examples -/

/-- Bits from a `0`/`1` string (for the examples). -/
private def bs (s : String) : List Bool := s.toList.filterMap fun
  | '0' => some false
  | '1' => some true
  | _ => none

/-- The rows of a bitmap as `0`/`1` strings (for the examples). -/
private def rowsOf (r : Except Error (Bitmap × List Bool)) : Option (List String) :=
  match r with
  | .ok (b, _) =>
    some (b.rows.map fun row => String.ofList (row.map fun p => if p then '1' else '0'))
  | .error _ => none

/-- The bits left after decoding (for the examples). -/
private def restOf (r : Except Error (Bitmap × List Bool)) : Option (List Bool) :=
  match r with
  | .ok (_, rest) => some rest
  | .error _ => none

/-- The error of a failed decode as (kind is truncated, offset, detail `a`). -/
private def errOf (r : Except Error (Bitmap × List Bool)) : Option (Bool × Nat × Nat) :=
  match r with
  | .ok _ => none
  | .error e => some (e.kind == .truncated, e.offset, e.a)

-- An all-white 8×2 region: one `V0` per row (`b1 = w` on a white reference row), padding
-- to the byte boundary, then three more bits are left.
#guard rowsOf (decode 8 2 (bs "11 000000 101")) = some ["00000000", "00000000"]
#guard restOf (decode 8 2 (bs "11 000000 101")) = some (bs "101")
#guard (rowsOf (decode 8 2 (bs "11")), restOf (decode 8 2 (bs "11"))) =
  (some ["00000000", "00000000"], some [])

-- Horizontal mode: `H`, white 2 (`0111`), black 3 (`10`), then `V0` to the end; the second
-- row copies the first by three `V0`s; the third is `VR1`, `VL1`, `V0`: `b1 = 2` → `a1 = 3`
-- (black from 3), `b1 = 5` → `a1 = 4`, then `b1 = 8`.
#guard rowsOf (decode 8 3 (bs "001 0111 10 1  111  011 010 1")) =
  some ["00111000", "00111000", "00010000"]

-- Pass mode: on the reference row `00111000`, `P` moves `a0` (white) to `b2 = 5`; `V0`
-- then reaches `w`: an all-white row.
#guard rowsOf (decode 8 2 (bs "001 0111 10 1  0001 1")) = some ["00111000", "00000000"]
-- Pass mode from a black `a0`: `V0` (black from `b1 = 2`), then `P` paints up to the
-- reference's `b2 = 8`.
#guard rowsOf (decode 8 2 (bs "001 0111 10 1  1 0001")) = some ["00111000", "00111111"]

-- A black run longer than 63: `H`, white 0 (`00110101`), black 64 (make-up `0000001111`)
-- + 2 (`11`) → black from 0 to 66 in a 70-pixel row, then `V0`.
#guard rowsOf (decode 70 1 (bs "001 00110101 0000001111 11 1")) =
  some [String.ofList (List.replicate 66 '1' ++ List.replicate 4 '0')]

-- Clamping as jbig2dec: a white run of 10 in a row of 8 stops at the row's end.
#guard rowsOf (decode 8 1 (bs "001 00111 10")) = some ["00000000"]
-- `VR3` past the end keeps `a1 = b1` (here `b1 = w`).
#guard rowsOf (decode 8 1 (bs "0000011")) = some ["00000000"]

-- `EOFB` after the last row is consumed, then the input is aligned.
#guard restOf (decode 8 1 (bs "1 000000000001 000000000001 0000000 11110000")) =
  some (bs "11110000")
-- Without `EOFB` the same bits are just aligned.
#guard restOf (decode 8 1 (bs "1 0000000 11110000")) = some (bs "11110000")
-- `EOFB` before the last row is an error (`a = 4`, at byte 0).
#guard errOf (decode 8 2 (bs "1 000000000001 000000000001 0000000")) = some (false, 0, 4)
-- Running out of bits is `truncated` (also inside a code: eleven zeros begin `EOL`); an
-- extension code is `malformed` with `a = 3`; twelve zeros then a one is no mode code at
-- all and is `malformed` with `a = 1`.
#guard errOf (decode 8 2 (bs "1")) = some (true, 0, 0)
#guard errOf (decode 8 1 (bs "001 0111")) = some (true, 0, 0)
#guard errOf (decode 8 1 (bs "0000001111")) = some (false, 0, 3)
#guard errOf (decode 8 1 (bs "00000000000")) = some (true, 0, 0)
#guard errOf (decode 8 1 (bs "000000000000 1")) = some (false, 0, 1)
-- An invalid white run code (`00000000 0000 1…`) is `malformed` with `a = 2`.
#guard errOf (decode 8 1 (bs "001 000000000000 1111")) = some (false, 0, 2)

/-! ### A real MMR region

SerenityOS `Tests/LibGfx/test-inputs/jbig2/bitmap-mmr.jbig2` (corpus group `serenity`,
409 bytes, SHA-256 `2520b6c66902b7b9b29e4bdfd5675ee385e88291340e8fff850ef814938c4ba6`) is
one immediate lossless generic region (segment 1, data at byte 54) of 399 × 400 pixels at
(0, 0) with MMR = 1 on a white 399 × 400 page; its MMR data are bytes 72–397 (326 bytes).
Below are its first 200 bytes, which hold the first 212 rows (78 white rows, then the
picture). The expected values come from `jbig2dec -t pbm` (0.20) on the whole file: the
FNV-1a 64-bit hash of the first 212 rows of its PBM raster (50 bytes per row, padding bits
0) and their number of black pixels. The whole region (all 326 bytes, 400 rows), hayro's
`generic_mmr.jbig2` (163 × 109), `generic_unknown_length_mmr.jbig2` (with `EOFB`) and
artifex `042_3.jb2` were also compared with jbig2dec in a scratch run (task 3.7a report).
-/

/-- The first 200 bytes of the MMR data of `bitmap-mmr.jbig2`. -/
private def bitmapMmr200 : List UInt8 := [
  0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xfc, 0xb7, 0x81, 0xc2, 0x21, 0x8d,
  0x9a, 0x04, 0x1d, 0x07, 0x41, 0xe1, 0xd3, 0xc3, 0xa0, 0xf7, 0xbd, 0xe1, 0xef, 0x77, 0xdd,
  0xf0, 0xed, 0xdb, 0x87, 0x86, 0xe5, 0xbd, 0x03, 0x4a, 0x1b, 0x87, 0xb7, 0x2b, 0xb9, 0x07,
  0x84, 0x1b, 0x70, 0x83, 0x6e, 0x9b, 0xd3, 0x0d, 0xfb, 0xa6, 0xdc, 0x9a, 0x0f, 0xe1, 0x06,
  0x9b, 0x70, 0x83, 0xde, 0x9a, 0xb7, 0x4d, 0x7e, 0xaf, 0x4e, 0xdb, 0xeb, 0xd3, 0x56, 0xfa,
  0xdf, 0xdb, 0xea, 0xfd, 0x36, 0xfa, 0xfd, 0x3b, 0xb5, 0xbf, 0x09, 0xf6, 0x95, 0xbe, 0x17,
  0xb4, 0x13, 0x6e, 0xd2, 0xbc, 0x30, 0x93, 0x78, 0x61, 0x05, 0xb8, 0xab, 0xd3, 0xb8, 0x5b,
  0x84, 0xde, 0x16, 0xe1, 0x37, 0xad, 0xc2, 0x20, 0xda, 0x3b, 0xb8, 0x41, 0x6f, 0x5b, 0xb8,
  0x49, 0xde, 0x12, 0xbb, 0xa0, 0x9d, 0xba, 0x0a, 0xdf, 0x4f, 0x74, 0x15, 0xb7, 0xa7, 0xba,
  0x56, 0xde, 0x13, 0xbe, 0x15, 0xde, 0xb7, 0xd5, 0xde, 0x13, 0xbe, 0x15, 0xb7, 0x61, 0x3f,
  0x85, 0x6d, 0xda, 0x7f, 0x0a, 0xdb, 0xb0, 0x9d, 0xed, 0x6d, 0xc3, 0x09, 0xb6, 0xe1, 0x85,
  0xf1, 0x6d, 0xbf, 0xdb, 0x6f, 0xdd, 0xb7, 0xf7, 0xde, 0xf7, 0xde, 0xef, 0xfb, 0x4f, 0xee,
  0xd3, 0xf7, 0xb5, 0xda, 0xe1, 0x85, 0x70, 0xc2, 0xe2, 0xff, 0xfd, 0xdf, 0xff, 0xf7, 0x7f,
  0xff, 0xff, 0xff, 0xff, 0xff]

/-- FNV-1a (64 bits) of a byte list. -/
private def fnv1a (l : List UInt8) : UInt64 :=
  l.foldl (fun h b => (h ^^^ b.toUInt64) * 0x100000001b3) 0xcbf29ce484222325

/-- The number of black pixels of a bitmap. -/
private def blackCount (b : Bitmap) : Nat := (b.rows.map fun r => r.count true).sum

#guard match decodeBytes 399 212 bitmapMmr200 with
  | .ok (b, _) => (fnv1a b.pbm, blackCount b) == (0xf33a4e132454712f, 7100)
  | .error _ => false
-- 213 rows do not fit in these 200 bytes: the data ends inside row 212.
#guard match decodeBytes 399 213 bitmapMmr200 with
  | .ok _ => false
  | .error e => e.kind == .truncated

end JBIG2.Spec.Mmr
