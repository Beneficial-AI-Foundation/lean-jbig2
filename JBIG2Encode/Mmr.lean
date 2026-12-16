import JBIG2Spec.Mmr

/-!
# Reference MMR encoder (T.88 6.2.6, ITU-T T.6; encoder side)

Plan.md §4 (C7: "decode inverts encode" for MMR), §5.2 "MMR", §5.3 (reference encoder:
tests and proofs only).

The mirror of the spec decoder `JBIG2.Spec.Mmr.decode` (`JBIG2Spec/Mmr.lean`). Every row
(the coding line `cur`) is coded against the row above it (the reference line `ref`; an
all-white row for the first one) with T.6's two-dimensional modes, and the codes are
taken from the decoder's own tables (`JBIG2Spec/MmrTables.lean`).

## Mode choice (T.6 §2.2, as libtiff `Fax3Encode2DRow` makes it)

The encoder keeps the decoder's `a0` (`none` = the imaginary start of the row) and its
colour `black`, and finds the changing elements with **the decoder's own functions**:

* `a1 = Spec.Mmr.b1 cur w a0 black` — the first element of the coding line after `a0`
  whose colour differs from `a0`'s (on the coding line the pixel at `a0` always has
  `a0`'s colour, so this is the next changing element); `a2 = Spec.Mmr.nextChange cur w
  (some a1)`;
* `b1 = Spec.Mmr.b1 ref w a0 black`, `b2 = Spec.Mmr.b2 ref w a0 black`.

Then: **pass** if `b2 < a1` (`a0 := b2`); else **vertical** `V(a1 − b1)` if
`|a1 − b1| ≤ 3` (`a0 := a1`, the colour changes); else **horizontal** with the run
lengths `a1 − a0` (colour of `a0`; from the imaginary start `a0` counts as 0) and
`a2 − a1` (`a0 := a2`). The row ends once `a0` is a column `≥ w`, exactly the decoder's
`rowDone`. Because the decoder recomputes `b1`/`b2` with the same functions on the same
reference row, every step of the row round trip is one mode: the decoder reads back the
mode code (`lookup_of_mem`), and the step it takes equals the encoder's.

A run length is coded as libtiff's `putspan` does: `2560` extended make-up codes while
the run is `≥ 2624`, then one make-up code `64·⌊r/64⌋` if `r ≥ 64` (`≤ 1728` from the
colour's make-up table, `1792–2560` from the extended table), then the terminating code
`r mod 64`. `runBits` finds each code by value in `Spec.Mmr.runCodes`.

## The region

`encode b eofb` codes the rows of `b` in order (the first against an all-white row, each
later one against the row before it), then `EOFB` when `eofb`. `encodeBytes` packs the
bits most significant first and pads the last byte with zeros, which is what the
decoder's final byte alignment skips.

## Proved and tested

* `decodeRow_encodeRow`: the spec's `decodeRow` inverts `encodeRow` on any row `cur` (of
  width `cur.length`) against any reference row, followed by any bits, given fuel above
  the length of the row's code (`decodeRows` gives `bits.length + 1`). The proof is one
  lemma per mode (`pass_step`, `vertical_step`, `horizontal_step`) under the invariant
  `Inv` (the decoder's row is `prefixRow cur a0`; the pixel at `a0` has `a0`'s colour),
  plus `readRun_runBits` for the run lengths and `lookup_of_mem` for every code.
* `decodeRows_encodeRows` and **`decode_encode`**: `decode b.width b.height (encode b
  eofb) = .ok (b, [])` for every well-formed bitmap, with or without `EOFB` — C7's
  "decode inverts encode" against the spec decoder, on bit lists. Left for 3.8: the same
  through bytes (`encodeBytes`/`decodeBytes`, i.e. `bitsOfList ∘ packBits` and the
  decoder's alignment) and fast = spec.
* `#guard`s: the round trip through bytes on pseudo-random bitmaps (widths 1–64, heights
  1–40, three densities, with and without `EOFB`) and on wide rows with runs ≥ 64,
  ≥ 1792 and ≥ 2624; re-encoding 212 rows of a real MMR region reproduces the original
  stream bit for bit.

**Caveat (secondary sources):** neither T.6 nor T.88 was read (`docs/standard.md` §1);
the mode choice and run splitting follow libtiff `libtiff/tif_fax3.c`
(`Fax3Encode2DRow`, `putspan`) at `libsdl-org/libtiff@b31e0f88a7d2e654239ea9a60e6cb0fc26983d75`
and are to be re-checked against T.6 §2.2.
-/

namespace JBIG2.Encode.Mmr

open JBIG2 JBIG2.Spec.Mmr

/-! ## Codes -/

/-- The code of value `v` in table `t`: the code of its first entry with value `v` (`[]`
if there is none). -/
def codeOf {α : Type} [BEq α] (t : List (List Bool × α)) (v : α) : List Bool :=
  match t.find? (fun e => e.2 == v) with
  | some e => e.1
  | none => []

/-- The code of mode `m` in `modeCodes`. -/
def modeCode (m : Mode) : List Bool := codeOf modeCodes m

/-- The code of run length `v` in the run table of colour `black` (`[]` if `v` has none:
only `0–63` and `64·k` for `1 ≤ k ≤ 40` have one). -/
def runCode (black : Bool) (v : Nat) : List Bool := codeOf (runCodes black) v

/-- The codes of a run of `n` pixels of colour `black` (libtiff `putspan`): `2560` codes
while `n ≥ 2624`, then a make-up code if `n ≥ 64`, then a terminating code. -/
def runBits (black : Bool) (n : Nat) : List Bool :=
  if n ≥ 2624 then runCode black 2560 ++ runBits black (n - 2560)
  else if n ≥ 64 then runCode black (64 * (n / 64)) ++ runCode black (n % 64)
  else runCode black n
termination_by n
decreasing_by omega

/-! ## Rows -/

/-- Codes the rest of a coding line `cur` of width `w` against the reference line `ref`
from `a0` with colour `black` (see the module doc for the mode choice). `fuel` bounds the
number of modes; `w + 1` is always enough, since `a0` moves right at every step. -/
def encodeRowFrom (ref cur : List Bool) (w : Nat) :
    (fuel : Nat) → (a0 : Option Nat) → (black : Bool) → List Bool
  | 0, _, _ => []
  | fuel + 1, a0, black =>
    if rowDone w a0 then []
    else
      let a1 := b1 cur w a0 black
      let rb1 := b1 ref w a0 black
      let rb2 := b2 ref w a0 black
      if rb2 < a1 then modeCode .pass ++ encodeRowFrom ref cur w fuel (some rb2) black
      else if a1 ≤ rb1 + 3 ∧ rb1 ≤ a1 + 3 then
        modeCode (.vertical ((a1 : Int) - rb1)) ++
          encodeRowFrom ref cur w fuel (some a1) (!black)
      else
        let a2 := nextChange cur w (some a1)
        modeCode .horizontal ++ runBits black (a1 - a0.getD 0) ++ runBits (!black) (a2 - a1) ++
          encodeRowFrom ref cur w fuel (some a2) black

/-- **Codes one row** `cur` (width `cur.length`) against the reference row `ref`. -/
def encodeRow (ref cur : List Bool) : List Bool :=
  encodeRowFrom ref cur cur.length (cur.length + 1) none false

/-- Codes the rows in order, the first against `ref`, each later one against the row
before it. -/
def encodeRows : (ref : List Bool) → List (List Bool) → List Bool
  | _, [] => []
  | ref, row :: rows => encodeRow ref row ++ encodeRows row rows

/-- **MMR encoding of a bitmap** (T.88 6.2.6): its rows against an all-white first
reference row, then `EOFB` when `eofb`. The decoder `Spec.Mmr.decode b.width b.height`
inverts it for a well-formed `b`. -/
def encode (b : Spec.Bitmap) (eofb : Bool) : List Bool :=
  encodeRows (List.replicate b.width false) b.rows ++ (if eofb then eofbCode else [])

/-- Packs bits into bytes, most significant bit first; the last byte is padded with
zeros. -/
def packBits : List Bool → List UInt8
  | [] => []
  | b :: bs =>
    let chunk := (b :: bs).take 8
    UInt8.ofNat (bitsToNat 0 (chunk ++ List.replicate (8 - chunk.length) false)) ::
      packBits ((b :: bs).drop 8)
termination_by l => l.length
decreasing_by simp; omega

/-- MMR encoding as bytes (`encode`, packed by `packBits`). -/
def encodeBytes (b : Spec.Bitmap) (eofb : Bool) : List UInt8 :=
  packBits (encode b eofb)

/-! ## The round trip (C7 against the spec decoder) -/

/-- A value that has a code in `t` gets one from `codeOf`. -/
private theorem codeOf_mem {α : Type} [BEq α] [LawfulBEq α] {t : List (List Bool × α)} {v : α}
    (h : ∃ c, (c, v) ∈ t) : (codeOf t v, v) ∈ t := by
  unfold codeOf
  obtain ⟨c, hc⟩ := h
  have hs : (t.find? (fun e => e.2 == v)).isSome := by
    rw [List.find?_isSome]; exact ⟨(c, v), hc, by simp⟩
  cases hf : t.find? (fun e => e.2 == v) with
  | none => rw [hf] at hs; simp at hs
  | some e =>
    have h1 := List.mem_of_find?_eq_some hf
    have h2 := List.find?_some hf
    simp only [beq_iff_eq] at h2
    rw [← h2]; exact h1

/-- `firstDiff` is at most the length. -/
private theorem firstDiff_le (a : Bool) (l : List Bool) : firstDiff a l ≤ l.length := by
  induction l with
  | nil => simp [firstDiff]
  | cons b l ih => simp only [firstDiff]; split <;> simp <;> omega

/-- Before `firstDiff a l`, every element is `a`. -/
private theorem firstDiff_get (a : Bool) (l : List Bool) (d : Bool) :
    ∀ i, i < firstDiff a l → l.getD i d = a := by
  induction l with
  | nil => simp [firstDiff]
  | cons b l ih =>
    intro i hi
    simp only [firstDiff] at hi
    split at hi
    · rename_i hb
      cases i with
      | zero => simpa using hb
      | succ i => simpa using ih i (by omega)
    · omega

/-- At `firstDiff a l` (inside `l`), the element differs from `a`. -/
private theorem firstDiff_at (a : Bool) (l : List Bool) (d : Bool) :
    firstDiff a l < l.length → l.getD (firstDiff a l) d ≠ a := by
  induction l with
  | nil => simp [firstDiff]
  | cons b l ih =>
    intro h
    simp only [firstDiff] at h ⊢
    split
    · rename_i hb
      simp only [hb, ↓reduceIte, List.length_cons] at h
      simpa using ih (by omega)
    · rename_i hb; simpa using hb

/-- `nextChange` from a column of any list stays within `(x, w]`. -/
private theorem nextChange_some_bounds (l : List Bool) (w x : Nat) (hx : x < w) :
    x < nextChange l w (some x) ∧ nextChange l w (some x) ≤ w := by
  simp only [nextChange, hx, ↓reduceIte]
  have := firstDiff_le (pixel l x) ((l.take w).drop (x + 1))
  simp only [List.length_drop, List.length_take] at this
  omega

/-- From the imaginary start, `nextChange` is at most `w`. -/
private theorem nextChange_none_le (l : List Bool) (w : Nat) : nextChange l w none ≤ w := by
  simp only [nextChange]
  have := firstDiff_le false (l.take w)
  simp only [List.length_take] at this
  omega

/-- `nextChange` from a column never moves left. -/
private theorem nextChange_ge (l : List Bool) (w x : Nat) : x ≤ nextChange l w (some x) := by
  by_cases hx : x < w
  · exact Nat.le_of_lt (nextChange_some_bounds l w x hx).1
  · simp [nextChange, hx]

/-- `pixel` unfolded. -/
private theorem pixel_eq_getD (l : List Bool) (i : Nat) : pixel l i = l.getD i false := rfl

/-- On the coding line (`w = cur.length`), from a column. -/
private theorem nextChange_some_spec (cur : List Bool) (x : Nat) (hx : x < cur.length) :
    (∀ i, x ≤ i → i < nextChange cur cur.length (some x) → pixel cur i = pixel cur x) ∧
    (nextChange cur cur.length (some x) < cur.length →
      pixel cur (nextChange cur cur.length (some x)) ≠ pixel cur x) := by
  have hn : nextChange cur cur.length (some x) =
      x + 1 + firstDiff (pixel cur x) (cur.drop (x + 1)) := by
    simp [nextChange, hx]
  rw [hn]
  have hg : ∀ j, (cur.drop (x + 1)).getD j false = cur.getD (x + 1 + j) false := by
    intro j; simp [List.getD_eq_getElem?_getD]
  refine ⟨?_, ?_⟩
  · intro i h1 h2
    by_cases hix : i = x
    · rw [hix]
    · have := firstDiff_get (pixel cur x) (cur.drop (x + 1)) false (i - (x + 1)) (by omega)
      rw [hg] at this
      rw [pixel_eq_getD, show i = x + 1 + (i - (x + 1)) by omega, this]
  · intro h
    have := firstDiff_at (pixel cur x) (cur.drop (x + 1)) false (by simp; omega)
    rwa [hg] at this

/-- On the coding line, from the imaginary start: the first black pixel. -/
private theorem nextChange_none_spec (cur : List Bool) :
    nextChange cur cur.length none ≤ cur.length ∧
    (∀ i, i < nextChange cur cur.length none → pixel cur i = false) ∧
    (nextChange cur cur.length none < cur.length → pixel cur (nextChange cur cur.length none) = true) := by
  have hn : nextChange cur cur.length none = firstDiff false cur := by simp [nextChange]
  rw [hn]
  refine ⟨firstDiff_le _ _, fun i h => firstDiff_get false cur false i h, fun h => ?_⟩
  have := firstDiff_at false cur false h
  simpa [pixel_eq_getD] using this

/-- `readCode` reads back a code of a prefix-free table, followed by anything. -/
private theorem readCode_of_mem {α : Type} {t : List (List Bool × α)} (ht : PrefixFree t)
    {c : List Bool} {v : α} (hm : (c, v) ∈ t) (kind total : Nat) (more : List Bool) :
    readCode t kind total (c ++ more) = .ok (v, more) := by
  simp [readCode, lookup_of_mem ht hm]

/-- A value of a table has a code. -/
private theorem exists_of_mem_map {α : Type} {t : List (List Bool × α)} {v : α} (h : v ∈ t.map Prod.snd) :
    ∃ c, (c, v) ∈ t := by
  rw [List.mem_map] at h
  obtain ⟨e, he, hv⟩ := h
  exact ⟨e.1, by rw [← hv]; exact he⟩

/-- A run length that has a code. -/
def Codable (v : Nat) : Prop := v < 64 ∨ (v % 64 = 0 ∧ 64 ≤ v ∧ v ≤ 2560)

/-- Every codable run length gets its code from `runCode`, in the table of its colour. -/
theorem runCode_mem (c : Bool) {v : Nat} (hv : Codable v) : (runCode c v, v) ∈ runCodes c := by
  apply codeOf_mem
  obtain ⟨tw, tb⟩ := terminating_values
  obtain ⟨mw, mb⟩ := makeUp_values
  have he := extendedMakeUp_values
  have hT : v < 64 → v ∈ (List.range 64) := fun h => List.mem_range.mpr h
  have hM : v % 64 = 0 → 64 ≤ v → v ≤ 1728 →
      v ∈ (List.range 27).map (fun k => 64 * (k + 1)) := by
    intro h1 h2 h3
    rw [List.mem_map]; exact ⟨v / 64 - 1, List.mem_range.mpr (by omega), by omega⟩
  have hE : v % 64 = 0 → 1792 ≤ v → v ≤ 2560 →
      v ∈ (List.range 13).map (fun k => 64 * (k + 28)) := by
    intro h1 h2 h3
    rw [List.mem_map]; exact ⟨v / 64 - 28, List.mem_range.mpr (by omega), by omega⟩
  cases c <;> simp only [runCodes, Bool.false_eq_true, ↓reduceIte, whiteCodes, blackCodes,
    List.mem_append]
  · rcases hv with h | ⟨h1, h2, h3⟩
    · obtain ⟨c, hc⟩ := exists_of_mem_map (by rw [tw]; exact hT h); exact ⟨c, .inl (.inl hc)⟩
    · by_cases h4 : v ≤ 1728
      · obtain ⟨c, hc⟩ := exists_of_mem_map (by rw [mw]; exact hM h1 h2 h4)
        exact ⟨c, .inl (.inr hc)⟩
      · obtain ⟨c, hc⟩ := exists_of_mem_map (by rw [he]; exact hE h1 (by omega) h3)
        exact ⟨c, .inr hc⟩
  · rcases hv with h | ⟨h1, h2, h3⟩
    · obtain ⟨c, hc⟩ := exists_of_mem_map (by rw [tb]; exact hT h); exact ⟨c, .inl (.inl hc)⟩
    · by_cases h4 : v ≤ 1728
      · obtain ⟨c, hc⟩ := exists_of_mem_map (by rw [mb]; exact hM h1 h2 h4)
        exact ⟨c, .inl (.inr hc)⟩
      · obtain ⟨c, hc⟩ := exists_of_mem_map (by rw [he]; exact hE h1 (by omega) h3)
        exact ⟨c, .inr hc⟩

/-- Run-length codes have at least two bits. -/
private theorem runCode_length (c : Bool) {v : Nat} (hv : Codable v) : 2 ≤ (runCode c v).length := by
  have hm := runCode_mem c hv
  obtain ⟨-, hw, hb⟩ := code_lengths
  rw [List.all_eq_true] at hw hb
  cases c
  · have := hw _ hm; simp at this; omega
  · have := hb _ hm; simp at this; omega

/-- One step of `readRun` on a run-length code. -/
private theorem readRun_runCode (c : Bool) {v : Nat} (hv : Codable v) (total fuel : Nat)
    (more : List Bool) :
    readRun c total (fuel + 1) (runCode c v ++ more) =
      if v < 64 then .ok (v, more) else
        match readRun c total fuel more with
        | .error e => .error e
        | .ok (r, rest') => .ok (v + r, rest') := by
  simp only [readRun, readCode_of_mem (runCodes_prefixFree c) (runCode_mem c hv)]
  rfl

/-- The decoder reads a run back. -/
theorem readRun_runBits (c : Bool) (total : Nat) (n : Nat) :
    ∀ fuel more, (runBits c n).length < fuel →
      readRun c total fuel (runBits c n ++ more) = .ok (n, more) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro fuel more hf
    rw [runBits] at hf ⊢
    by_cases h1 : n ≥ 2624
    · simp only [h1, ↓reduceIte, List.length_append] at hf ⊢
      have hc : Codable 2560 := by unfold Codable; omega
      have hl := runCode_length c hc
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      rw [List.append_assoc, readRun_runCode c hc,
        ih (n - 2560) (by omega) f more (by omega)]
      simp only [show ¬ (2560 < 64) by omega, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq,
        and_true]
      omega
    · by_cases h2 : n ≥ 64
      · simp only [h1, h2, ↓reduceIte, List.length_append] at hf ⊢
        have hc : Codable (64 * (n / 64)) := by unfold Codable; omega
        have hc' : Codable (n % 64) := by unfold Codable; omega
        have hl := runCode_length c hc
        have hl' := runCode_length c hc'
        obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
        obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
        rw [List.append_assoc, readRun_runCode c hc, readRun_runCode c hc']
        simp only [show ¬ (64 * (n / 64) < 64) by omega, show n % 64 < 64 by omega,
          ↓reduceIte, Except.ok.injEq, Prod.mk.injEq, and_true]
        omega
      · simp only [h1, h2, ↓reduceIte] at hf ⊢
        have hc : Codable n := by unfold Codable; omega
        obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
        rw [readRun_runCode c hc]
        simp only [show n < 64 by omega, ↓reduceIte]

/-- The row decoded so far: the pixels of `cur` before column `p`, white after. -/
def prefixRow (cur : List Bool) (p : Nat) : List Bool :=
  cur.mapIdx fun i c => decide (i < p) && c

/-- Nothing decoded yet: the white row. -/
private theorem prefixRow_zero (cur : List Bool) : prefixRow cur 0 = List.replicate cur.length false := by
  apply List.ext_getElem <;> simp [prefixRow]

/-- Everything decoded: the row itself. -/
private theorem prefixRow_ge (cur : List Bool) (p : Nat) (h : cur.length ≤ p) : prefixRow cur p = cur := by
  apply List.ext_getElem
  · simp [prefixRow]
  · intro i h1 h2; simp [prefixRow]; omega

/-- Painting a black stretch of `cur` extends the decoded prefix. -/
private theorem paint_prefixRow (cur : List Bool) (x y : Nat) (hxy : x ≤ y)
    (hb : ∀ i, x ≤ i → i < y → pixel cur i = true) :
    paint (prefixRow cur x) x y = prefixRow cur y := by
  apply List.ext_getElem
  · simp [paint, prefixRow]
  · intro i h1 h2
    simp only [paint, prefixRow, List.getElem_mapIdx]
    have hp := hb i
    simp only [pixel_eq_getD, List.getD_eq_getElem?_getD] at hp
    rw [List.getElem?_eq_getElem (by simpa [paint, prefixRow] using h1)] at hp
    simp only [Option.getD_some] at hp
    by_cases h3 : i < x
    · simp [h3, show i < y by omega]; intro h; omega
    · by_cases h4 : i < y
      · simp [h3, h4, hp (by omega) h4]; omega
      · simp [h3, h4]

/-- A white stretch of `cur` extends the decoded prefix without painting. -/
private theorem prefixRow_white (cur : List Bool) (x y : Nat) (hxy : x ≤ y)
    (hw : ∀ i, x ≤ i → i < y → pixel cur i = false) :
    prefixRow cur x = prefixRow cur y := by
  apply List.ext_getElem
  · simp [prefixRow]
  · intro i h1 h2
    simp only [prefixRow, List.getElem_mapIdx]
    have hp := hw i
    simp only [pixel_eq_getD, List.getD_eq_getElem?_getD] at hp
    rw [List.getElem?_eq_getElem (by simpa [prefixRow] using h1)] at hp
    simp only [Option.getD_some] at hp
    by_cases h3 : i < x
    · simp [h3, show i < y by omega]
    · by_cases h4 : i < y
      · simp [h3, h4, hp (by omega) h4]
      · simp [h3, h4]

/-- A mode of the table gets its code from `modeCode`. -/
private theorem modeCode_mem {m : Mode} (h : m ∈ modeCodes.map Prod.snd) : (modeCode m, m) ∈ modeCodes :=
  codeOf_mem (exists_of_mem_map h)

/-- Mode codes have at least one bit. -/
private theorem modeCode_length {m : Mode} (h : m ∈ modeCodes.map Prod.snd) : 1 ≤ (modeCode m).length := by
  have hm := modeCode_mem h
  obtain ⟨hw, -⟩ := code_lengths
  rw [List.all_eq_true] at hw
  have := hw _ hm; simp at this; omega

/-- The vertical modes `V(d)`, `|d| ≤ 3`, are in the mode table. -/
private theorem vertical_mem (d : Int) (h1 : -3 ≤ d) (h2 : d ≤ 3) : Mode.vertical d ∈ modeCodes.map Prod.snd := by
  have : d = -3 ∨ d = -2 ∨ d = -1 ∨ d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- The encoder's invariant: the row starts white; the pixel at `a0` has `a0`'s colour. -/
def Inv (cur : List Bool) (a0 : Option Nat) (black : Bool) : Prop :=
  (a0 = none → black = false) ∧
    (∀ x, a0 = some x → x ≤ cur.length ∧ (x < cur.length → pixel cur x = black))

/-- The steps left: the encoder's fuel bound. -/
def stepsLeft (w : Nat) : Option Nat → Nat
  | none => w + 1
  | some x => w - x

/-- `a1` (the coding line's next changing element) under the invariant. -/
private theorem a1_spec (cur : List Bool) (a0 : Option Nat) (black : Bool) (hI : Inv cur a0 black)
    (hnd : rowDone cur.length a0 = false) :
    b1 cur cur.length a0 black = nextChange cur cur.length a0 ∧
    a0.getD 0 ≤ nextChange cur cur.length a0 ∧ nextChange cur cur.length a0 ≤ cur.length ∧
    (∀ x, a0 = some x → x < nextChange cur cur.length a0) ∧
    (∀ i, a0.getD 0 ≤ i → i < nextChange cur cur.length a0 → pixel cur i = black) ∧
    (nextChange cur cur.length a0 < cur.length → pixel cur (nextChange cur cur.length a0) = !black) := by
  obtain ⟨hI1, hI2⟩ := hI
  cases a0 with
  | none =>
    have hb := hI1 rfl; subst hb
    obtain ⟨h1, h2, h3⟩ := nextChange_none_spec cur
    refine ⟨?_, by simp, h1, by simp, fun i _ hi => h2 i hi, h3⟩
    simp only [b1]
    split
    · rename_i h; have := h3 h.1; rw [this] at h; simp at h
    · rfl
  | some x =>
    have hx : x < cur.length := by simp [rowDone] at hnd; omega
    have hpx := (hI2 x rfl).2 hx
    obtain ⟨h1, h2⟩ := nextChange_some_bounds cur cur.length x hx
    obtain ⟨h3, h4⟩ := nextChange_some_spec cur x hx
    refine ⟨?_, by simp; omega, h2, fun y hy => by cases hy; exact h1, ?_, ?_⟩
    · simp only [b1]
      split
      · rename_i h; have := h4 h.1; rw [h.2, hpx] at this; simp at this
      · rfl
    · intro i hi1 hi2; rw [h3 i (by simpa using hi1) hi2, hpx]
    · intro h; have := h4 h; rw [hpx] at this; cases black <;> simp_all

/-- On any reference row, `b1` lies strictly right of a column `a0 < w`, and `b2` is at
least `b1`. -/
private theorem ref_bounds (ref : List Bool) (w x : Nat) (black : Bool) (hx : x < w) :
    x < b1 ref w (some x) black ∧ b1 ref w (some x) black ≤ b2 ref w (some x) black := by
  refine ⟨?_, nextChange_ge _ _ _⟩
  have h1 := (nextChange_some_bounds ref w x hx).1
  simp only [b1]
  split
  · rename_i h
    have := (nextChange_some_bounds ref w _ h.1).1
    omega
  · exact h1

/-- After `a1`: the next changing element `a2`. -/
private theorem a2_spec (cur : List Bool) (a1 : Nat) (black : Bool) (ha1 : a1 ≤ cur.length)
    (hc : a1 < cur.length → pixel cur a1 = !black) :
    a1 ≤ nextChange cur cur.length (some a1) ∧ nextChange cur cur.length (some a1) ≤ cur.length ∧
    (∀ i, a1 ≤ i → i < nextChange cur cur.length (some a1) → pixel cur i = !black) ∧
    (nextChange cur cur.length (some a1) < cur.length →
      pixel cur (nextChange cur cur.length (some a1)) = black) := by
  by_cases h : a1 < cur.length
  · obtain ⟨h1, h2⟩ := nextChange_some_bounds cur cur.length a1 h
    obtain ⟨h3, h4⟩ := nextChange_some_spec cur a1 h
    have hp := hc h
    refine ⟨by omega, h2, fun i hi1 hi2 => by rw [h3 i hi1 hi2, hp], fun hl => ?_⟩
    have := h4 hl; rw [hp] at this; cases black <;> simp_all
  · have : nextChange cur cur.length (some a1) = a1 := by simp [nextChange, h]
    rw [this]; refine ⟨Nat.le_refl _, ha1, fun i h1 h2 => by omega, fun h2 => by omega⟩

/-- The decoder's pass step, on the encoder's state. -/
private theorem pass_step (ref cur : List Bool) (a0 : Option Nat) (black : Bool) (hI : Inv cur a0 black)
    (hnd : rowDone cur.length a0 = false)
    (hp : b2 ref cur.length a0 black < nextChange cur cur.length a0) :
    passStep ref cur.length ⟨prefixRow cur (a0.getD 0), a0, black⟩ =
      ⟨prefixRow cur (b2 ref cur.length a0 black), some (b2 ref cur.length a0 black), black⟩ := by
  obtain ⟨-, -, -, -, h5, -⟩ := a1_spec cur a0 black hI hnd
  cases a0 with
  | none =>
    have hb := hI.1 rfl; subst hb
    simp only [passStep, RowState.mk.injEq, and_true]
    exact prefixRow_white cur 0 _ (Nat.zero_le _) fun i h1 h2 => h5 i h1 (by omega)
  | some x =>
    have hx : x < cur.length := by simp [rowDone] at hnd; omega
    obtain ⟨r1, r2⟩ := ref_bounds ref cur.length x black hx
    have hxp : x ≤ b2 ref cur.length (some x) black := by omega
    cases black with
    | false =>
      simp only [passStep, RowState.mk.injEq, and_true, Option.getD_some]
      exact prefixRow_white cur x _ hxp fun i h1 h2 => h5 i (by simpa using h1) (by omega)
    | true =>
      simp only [passStep, RowState.mk.injEq, and_true, Option.getD_some]
      refine ⟨paint_prefixRow cur x _ hxp fun i h1 h2 => h5 i (by simpa using h1) (by omega), ?_⟩
      simp only [Option.some.injEq]; omega

/-- The decoder's vertical step, on the encoder's state. -/
private theorem vertical_step (ref cur : List Bool) (a0 : Option Nat) (black : Bool)
    (hI : Inv cur a0 black) (hnd : rowDone cur.length a0 = false)
    (hv1 : nextChange cur cur.length a0 ≤ b1 ref cur.length a0 black + 3)
    (hv2 : b1 ref cur.length a0 black ≤ nextChange cur cur.length a0 + 3) :
    verticalStep ref cur.length
        ((nextChange cur cur.length a0 : Int) - b1 ref cur.length a0 black)
        ⟨prefixRow cur (a0.getD 0), a0, black⟩ =
      ⟨prefixRow cur (nextChange cur cur.length a0), some (nextChange cur cur.length a0),
        !black⟩ := by
  obtain ⟨-, h2, h3, h4, h5, -⟩ := a1_spec cur a0 black hI hnd
  have hvt : vTarget cur.length (b1 ref cur.length a0 black)
      ((nextChange cur cur.length a0 : Int) - b1 ref cur.length a0 black) =
      nextChange cur cur.length a0 := by
    generalize nextChange cur cur.length a0 = a1 at *
    generalize b1 ref cur.length a0 black = r at *
    unfold vTarget
    split
    · split <;> omega
    · split <;> omega
  simp only [verticalStep]
  rw [hvt]
  cases a0 with
  | none =>
    have hb := hI.1 rfl; subst hb
    simp only [RowState.mk.injEq, and_true]
    exact prefixRow_white cur 0 _ (Nat.zero_le _) fun i h1 h2 => h5 i h1 h2
  | some x =>
    have hxa := h4 x rfl
    cases black with
    | false =>
      simp only [RowState.mk.injEq, and_true, Option.getD_some]
      exact prefixRow_white cur x _ (by omega) fun i h1 h2 => h5 i (by simpa using h1) h2
    | true =>
      simp only [RowState.mk.injEq, Option.getD_some]
      refine ⟨paint_prefixRow cur x _ (by omega) fun i h1 h2 => h5 i (by simpa using h1) h2, ?_⟩
      simp only [Option.some.injEq, Bool.not_true, and_true]; omega

/-- The decoder's horizontal step, on the encoder's state. -/
private theorem horizontal_step (cur : List Bool) (a0 : Option Nat) (black : Bool)
    (hI : Inv cur a0 black) (hnd : rowDone cur.length a0 = false) :
    horizontalStep cur.length (nextChange cur cur.length a0 - a0.getD 0)
        (nextChange cur cur.length (some (nextChange cur cur.length a0)) -
          nextChange cur cur.length a0)
        ⟨prefixRow cur (a0.getD 0), a0, black⟩ =
      ⟨prefixRow cur (nextChange cur cur.length (some (nextChange cur cur.length a0))),
        some (nextChange cur cur.length (some (nextChange cur cur.length a0))), black⟩ := by
  obtain ⟨-, h2, h3, -, h5, h6⟩ := a1_spec cur a0 black hI hnd
  obtain ⟨g1, g2, g3, -⟩ := a2_spec cur _ black h3 h6
  simp only [horizontalStep]
  generalize nextChange cur cur.length (some (nextChange cur cur.length a0)) = a2 at *
  generalize nextChange cur cur.length a0 = a1 at *
  generalize a0.getD 0 = s at *
  simp only [show min (s + (a1 - s)) cur.length = a1 by omega,
    show min (a1 + (a2 - a1)) cur.length = a2 by omega, RowState.mk.injEq, and_true]
  cases black with
  | true =>
    simp only [↓reduceIte]
    rw [paint_prefixRow cur s a1 h2 h5]
    exact prefixRow_white cur a1 a2 g1 g3
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [prefixRow_white cur s a1 h2 h5]
    exact paint_prefixRow cur a1 a2 g1 g3

/-- The fuel bound after a step that moves `a0` right. -/
private theorem stepsLeft_next {w f p : Nat} {a0 : Option Nat} (hs : stepsLeft w a0 ≤ f + 1)
    (hp : p ≤ w) (hgt : ∀ x, a0 = some x → x < p) : stepsLeft w (some p) ≤ f := by
  cases a0 with
  | none => simp only [stepsLeft] at hs ⊢; omega
  | some x => have := hgt x rfl; simp only [stepsLeft] at hs ⊢; omega

/-- The invariant at a column. -/
private theorem inv_some {cur : List Bool} {p : Nat} {c : Bool} (hp : p ≤ cur.length)
    (hc : p < cur.length → pixel cur p = c) : Inv cur (some p) c := by
  unfold Inv
  refine ⟨fun h => (by cases h), fun x hx => ?_⟩
  cases hx; exact ⟨hp, hc⟩

/-- The row round trip from any encoder state. -/
theorem decodeRow_encodeRowFrom (ref cur : List Bool) (total : Nat) :
    ∀ (fE : Nat) (a0 : Option Nat) (black : Bool) (fD : Nat) (rest : List Bool),
      stepsLeft cur.length a0 ≤ fE → Inv cur a0 black →
      (encodeRowFrom ref cur cur.length fE a0 black).length < fD →
      decodeRow cur.length total ref fD ⟨prefixRow cur (a0.getD 0), a0, black⟩
        (encodeRowFrom ref cur cur.length fE a0 black ++ rest) = .ok (cur, rest) := by
  intro fE
  induction fE with
  | zero =>
    intro a0 black fD rest hs hI hl
    obtain ⟨g, rfl⟩ : ∃ g, fD = g + 1 := ⟨fD - 1, by omega⟩
    cases a0 with
    | none => simp [stepsLeft] at hs
    | some x =>
      simp only [stepsLeft] at hs
      simp [encodeRowFrom, decodeRow, rowDone, show cur.length ≤ x by omega,
        prefixRow_ge cur x (by omega)]
  | succ f ih =>
    intro a0 black fD rest hs hI hl
    obtain ⟨g, rfl⟩ : ∃ g, fD = g + 1 := ⟨fD - 1, by omega⟩
    by_cases hd : rowDone cur.length a0 = true
    · cases a0 with
      | none => simp [rowDone] at hd
      | some x =>
        simp only [rowDone, decide_eq_true_eq] at hd
        simp [encodeRowFrom, decodeRow, rowDone, hd, prefixRow_ge cur x hd]
    · have hnd : rowDone cur.length a0 = false := by simpa using hd
      obtain ⟨hA, h2, h3, h4, h5, h6⟩ := a1_spec cur a0 black hI hnd
      simp only [encodeRowFrom, hnd, hA, Bool.false_eq_true, ↓reduceIte] at hl ⊢
      by_cases hp : b2 ref cur.length a0 black < nextChange cur cur.length a0
      · -- pass
        simp only [hp, ↓reduceIte, List.length_append] at hl ⊢
        have hm : Mode.pass ∈ modeCodes.map Prod.snd := by decide +kernel
        have hml := modeCode_length hm
        have hgt : ∀ x, a0 = some x → x < b2 ref cur.length a0 black := by
          intro x hx; subst hx
          have := ref_bounds ref cur.length x black (by simp [rowDone] at hnd; omega)
          omega
        have hsb : a0.getD 0 ≤ b2 ref cur.length a0 black := by
          cases a0 with
          | none => simp
          | some x => have := hgt x rfl; simp; omega
        rw [List.append_assoc]
        simp only [decodeRow, hnd, Bool.false_eq_true, ↓reduceIte,
          readCode_of_mem modeCodes_prefixFree (modeCode_mem hm)]
        rw [pass_step ref cur a0 black hI hnd hp]
        exact ih _ _ g rest (stepsLeft_next hs (by omega) hgt)
          (inv_some (by omega) fun _ => h5 _ hsb hp) (by omega)
      · simp only [hp, ↓reduceIte] at hl ⊢
        by_cases hv : nextChange cur cur.length a0 ≤ b1 ref cur.length a0 black + 3 ∧
            b1 ref cur.length a0 black ≤ nextChange cur cur.length a0 + 3
        · -- vertical
          simp only [hv, and_self, ↓reduceIte, List.length_append] at hl ⊢
          have hm := vertical_mem ((nextChange cur cur.length a0 : Int) -
            b1 ref cur.length a0 black) (by omega) (by omega)
          have hml := modeCode_length hm
          rw [List.append_assoc]
          simp only [decodeRow, hnd, Bool.false_eq_true, ↓reduceIte,
            readCode_of_mem modeCodes_prefixFree (modeCode_mem hm)]
          rw [vertical_step ref cur a0 black hI hnd hv.1 hv.2]
          exact ih _ _ g rest (stepsLeft_next hs h3 h4) (inv_some h3 h6) (by omega)
        · -- horizontal
          simp only [hv, ↓reduceIte, List.length_append] at hl ⊢
          have hm : Mode.horizontal ∈ modeCodes.map Prod.snd := by decide +kernel
          have hml := modeCode_length hm
          obtain ⟨g1, g2, g3, g4⟩ := a2_spec cur _ black h3 h6
          simp only [List.append_assoc]
          simp only [decodeRow, hnd, Bool.false_eq_true, ↓reduceIte,
            readCode_of_mem modeCodes_prefixFree (modeCode_mem hm)]
          rw [readRun_runBits black total _ _ _ (by simp only [List.length_append]; omega)]
          simp only
          rw [readRun_runBits (!black) total _ _ _ (by simp only [List.length_append]; omega)]
          simp only
          rw [horizontal_step cur a0 black hI hnd]
          exact ih _ _ g rest (stepsLeft_next hs g2 fun x hx => by have := h4 x hx; omega)
            (inv_some g2 g4) (by omega)

/-- **Row round trip** (C7, one row): the spec decoder reads back a row `cur` coded
against any reference row `ref`, followed by any bits, given fuel for at least as many
mode codes as there are bits in the row's code. -/
theorem decodeRow_encodeRow (ref cur rest : List Bool) (total fuel : Nat)
    (hf : (encodeRow ref cur).length < fuel) :
    decodeRow cur.length total ref fuel (RowState.start cur.length) (encodeRow ref cur ++ rest) =
      .ok (cur, rest) := by
  have h := decodeRow_encodeRowFrom ref cur total (cur.length + 1) none false fuel rest
    (by simp [stepsLeft]) ⟨fun _ => rfl, fun x hx => by cases hx⟩ hf
  simpa [prefixRow_zero, RowState.start, encodeRow] using h

/-- The rows' round trip: `decodeRows` reads back rows of width `w` coded by
`encodeRows`, followed by any bits. -/
theorem decodeRows_encodeRows (w total : Nat) :
    ∀ (rows : List (List Bool)) (ref tail : List Bool), (∀ r ∈ rows, r.length = w) →
      decodeRows w total rows.length ref (encodeRows ref rows ++ tail) = .ok (rows, tail) := by
  intro rows
  induction rows with
  | nil => intro ref tail _; simp [encodeRows, decodeRows]
  | cons row rows ih =>
    intro ref tail hw
    have hrow : row.length = w := hw row (List.mem_cons_self ..)
    have hrows : ∀ r ∈ rows, r.length = w := fun r hr => hw r (List.mem_cons_of_mem _ hr)
    simp only [encodeRows, List.length_cons, List.append_assoc, decodeRows]
    have h := decodeRow_encodeRow ref row (encodeRows row rows ++ tail) total
      ((encodeRow ref row ++ (encodeRows row rows ++ tail)).length + 1)
      (by simp only [List.length_append]; omega)
    rw [hrow] at h
    rw [h]
    simp only [ih row tail hrows]

/-- **Bitmap round trip** (C7 for the spec decoder): MMR decoding inverts `encode` on a
well-formed bitmap, with or without `EOFB`, and leaves no bits. -/
theorem decode_encode (b : Spec.Bitmap) (hb : b.WF) (eofb : Bool) :
    decode b.width b.height (encode b eofb) = .ok (b, []) := by
  obtain ⟨w, h, rows⟩ := b
  obtain ⟨hl, hw⟩ := hb
  simp only at hl hw
  subst hl
  simp only [decode, encode]
  rw [decodeRows_encodeRows w _ rows _ _ hw]
  have hne : ¬ eofbCode <+: [] := by decide
  cases eofb <;> simp [skipEofb, align, hne]

/-! ## Tests

`decode ∘ encode = id` is proved above (`decode_encode`); the `#guard`s below run it on
pseudo-random bitmaps anyway, through bytes as well (`encodeBytes`, with a trailing byte
that must be returned untouched), check the run splitting on long runs and compare with a
real MMR stream. -/

/-- A 64-bit linear congruential generator (test data only). -/
private def lcg (s : Nat) : Nat :=
  (s * 6364136223846793005 + 1442695040888963407) % 18446744073709551616

/-- `h` pseudo-random rows of `w` pixels, each black with probability `d / 16`. -/
private def randRows (seed w h d : Nat) : List (List Bool) :=
  ((List.range h).foldl (fun (acc : List (List Bool) × Nat) _ =>
    let (row, s) := (List.range w).foldl (fun (r : List Bool × Nat) _ =>
      let s' := lcg r.2
      (r.1 ++ [decide ((s' / 8589934592) % 16 < d)], s')) ([], acc.2)
    (acc.1 ++ [row], s)) ([], seed)).1

/-- A row of `n` pixels made of alternating runs of colour `c`, `!c`, … with pseudo-random
lengths in `[1, maxRun]`. -/
private def runRowGo (maxRun : Nat) : (fuel : Nat) → Nat → Bool → Nat → List Bool →
    List Bool × Nat
  | 0, _, _, s, acc => (acc, s)
  | _ + 1, 0, _, s, acc => (acc, s)
  | f + 1, n, c, s, acc =>
    let s' := lcg s
    let r := min n ((s' / 8589934592) % maxRun + 1)
    runRowGo maxRun f (n - r) (!c) s' (acc ++ List.replicate r c)

/-- `h` rows of width `w` made of long pseudo-random runs. -/
private def runRows (w h maxRun seed : Nat) : List (List Bool) :=
  ((List.range h).foldl (fun (acc : List (List Bool) × Nat) i =>
    let (r, s) := runRowGo maxRun (w + 1) w (i % 2 == 1) acc.2 []
    (acc.1 ++ [r], s)) ([], seed)).1

/-- The bit-level round trip on rows of width `w`. -/
private def rt (w : Nat) (rows : List (List Bool)) (eofb : Bool) : Bool :=
  match decode w rows.length (encode ⟨w, rows.length, rows⟩ eofb) with
  | .ok (b, rest) => b.rows == rows && rest.isEmpty
  | .error _ => false

/-- The byte-level round trip, with one extra byte after the data. -/
private def rtBytes (w : Nat) (rows : List (List Bool)) (eofb : Bool) : Bool :=
  match decodeBytes w rows.length (encodeBytes ⟨w, rows.length, rows⟩ eofb ++ [0xA5]) with
  | .ok (b, rest) => b.rows == rows && rest == byteBits 0xA5
  | .error _ => false

/-- The longest run in a row. -/
private def longestRun (row : List Bool) : Nat :=
  (row.foldl (fun (acc : Nat × Nat × Option Bool) p =>
    let cur := if acc.2.2 == some p then acc.2.1 + 1 else 1
    (max acc.1 cur, cur, some p)) (0, 0, none)).1

-- The spec's worked example (`JBIG2Spec/Mmr.lean`): `H` white 2 black 3, `V0`; three
-- `V0`; `VR1`, `VL1`, `V0`.
#guard encode ⟨8, 3, [[false, false, true, true, true, false, false, false],
    [false, false, true, true, true, false, false, false],
    [false, false, false, true, false, false, false, false]]⟩ false =
  [false, false, true, false, true, true, true, true, false, true, true, true, true,
    false, true, true, false, true, false, true]

-- Random bitmaps: widths 1–64 and heights 1–40 (most widths not multiples of 8), low,
-- medium and high densities, with and without `EOFB`.
#guard (List.range 48).all fun i =>
  let w := (i * 37) % 64 + 1
  let h := (i * 13) % 40 + 1
  rt w (randRows i w h ([1, 8, 15].getD (i % 3) 1)) (i % 2 == 0)
#guard (List.range 24).all fun i =>
  let w := (i * 11) % 64 + 1
  let h := (i * 7) % 40 + 1
  rtBytes w (randRows (i + 1000) w h (i % 17)) (i % 2 == 1)
-- Extreme rows: all white, all black, alternating pixels; width 1.
#guard [List.replicate 50 false, List.replicate 50 true,
    (List.range 50).map (· % 2 == 0)].all fun r => rt 50 [r, r.reverse, r] true
#guard rt 1 [[true], [false], [true], [true]] false

-- Long runs: make-up codes (runs ≥ 64), extended make-up codes (≥ 1792) and repeated
-- `2560` codes (≥ 2624, here up to 5800).
#guard (runRows 6000 4 5800 7).any fun r => longestRun r ≥ 2624
#guard rt 6000 (runRows 6000 4 5800 7) true
#guard rtBytes 6000 (runRows 6000 3 5800 8) false
#guard rt 300 (runRows 300 10 200 9) false
#guard rt 5300 [List.replicate 2700 false ++ List.replicate 2600 true,
  List.replicate 1800 true ++ List.replicate 3500 false,
  List.replicate 5300 true] true
-- Run splitting as libtiff `putspan`: 2624 = 2560 + 64 + 0, 2623 = 2560 + 63.
#guard runBits false 2624 = runCode false 2560 ++ runCode false 64 ++
  runCode false 0
#guard runBits true 2623 = runCode true 2560 ++ runCode true 63

/-! ### A real MMR region

The first 212 rows of SerenityOS `bitmap-mmr.jbig2` (399 × 400; see the same example in
`JBIG2Spec/Mmr.lean`), decoded by the spec, re-encoded here: the encoder reproduces the
original stream bit for bit — its first 199 bytes (the last, partial byte differs only
because the original continues with row 213) — and the result decodes back. -/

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

#guard match decodeBytes 399 212 bitmapMmr200 with
  | .ok (b, _) =>
    let e := encodeBytes b false
    e.take 199 == bitmapMmr200.take 199 &&
      (match decodeBytes 399 212 e with
       | .ok (b', _) => b' == b
       | .error _ => false)
  | .error _ => false

end JBIG2.Encode.Mmr
