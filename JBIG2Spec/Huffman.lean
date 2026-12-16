import JBIG2.Bytes

/-!
# Spec: Huffman tables (T.88 Annex B)

Plan.md §4 (C4: "each of the fifteen standard tables is a prefix code; the code assignment of
B.3 produces a prefix code or rejects the lengths"), §5.1 (spec over lists), §5.2.

**Secondary sources only.** No text of T.88 has been read in this project (`docs/standard.md`
§1). The procedures below are transcribed from the step-by-step quotations of B.2–B.4 in
SerenityOS `JBIG2Loader.cpp`/`JBIG2Shared.cpp` (commit `5ed6498`), cross-checked against
jbig2dec `jbig2_huffman.c` (commit `27817ff`) and hayro-jbig2 `huffman_table.rs` (commit
`82b252b`). Re-check against the standard when its text is available.

## Table model (B.1)

A table is a list of *table lines* (`Line`). Each line has a prefix length `PREFLEN`, a range
length `RANGELEN` and a low value `RANGELOW`, and is one of:

* a **normal** line: it codes the values `RANGELOW … RANGELOW + 2^RANGELEN − 1`; the value is
  `RANGELOW + HTOFFSET`;
* the **lower range line**: it codes the values `… RANGELOW` (that is, below `HTLOW`, with
  `RANGELOW = HTLOW − 1`, B.2 step 7); `RANGELEN = 32` and the value is
  `RANGELOW − HTOFFSET`;
* the **upper range line**: it codes the values `RANGELOW …` (`RANGELOW = HTHIGH`, B.2 step 9);
  `RANGELEN = 32` and the value is `RANGELOW + HTOFFSET`;
* the **out-of-band** line (only when `HTOOB = 1`, B.2 step 10): no range; decoding it yields
  OOB.

A line with `PREFLEN = 0` gets no code (B.3 sets `LENCOUNT[0] = 0` and starts at `CURLEN = 1`)
and can never be decoded; user tables use this to leave out the lower or upper range line.

## Code assignment (B.3), `assignCodes`

Literally: (1) histogram `LENCOUNT` of the prefix lengths; (2) `LENMAX` the largest prefix
length, `CURLEN = 1`, `FIRSTCODE[0] = 0`, `LENCOUNT[0] = 0`; (3) while `CURLEN ≤ LENMAX`:
`FIRSTCODE[CURLEN] = (FIRSTCODE[CURLEN − 1] + LENCOUNT[CURLEN − 1]) × 2`,
`CURCODE = FIRSTCODE[CURLEN]`, and for every line in order whose `PREFLEN = CURLEN`, set its
code to `CURCODE` and increment `CURCODE`. The code of a line is the `PREFLEN`-bit binary
number `CODES[i]`, most significant bit first.

**Rejection rule** (B.3 itself never fails; the standard presumably requires the encoder to
supply valid lengths). `assignCodes` returns `none` exactly when some line with
`PREFLEN ≥ 1` has

* `PREFLEN > 255` (`maxPrefLen`). In a user table (B.2) `PREFLEN` is read with `HTPS` bits,
  `HTPS = ((flags >> 1) & 7) + 1 ≤ 8`, so `PREFLEN ≤ 255` always and this bound never rejects
  a parsed table; the standard tables (B.5) have codes of at most 9 bits. The bound only
  keeps `assignCodes` meaningful on arbitrary `Table`s and fixes the fast decoder's slow-path
  window (`JBIG2/Huffman.lean`, `peekBitsPad maxPrefLen`). This is hayro-jbig2's behaviour
  (`u8` prefix lengths, codes as bit vectors, "Prefix lengths go up to 255"); SerenityOS
  asserts every length is below 32 and jbig2dec's lookup table cannot hold codes longer than
  its maximum table size — both stricter than B.2 (task 4.5b raised the earlier cap of 32,
  plan §3 rule 5: do not reject what the standard allows); or
* `CODES[i] ≥ 2^PREFLEN`, i.e. the code does not fit its length (the lengths are
  over-subscribed). This is hayro-jbig2's rule (`HuffmanError::InvalidCode` when the running
  code overflows its length) and jbig2dec's ("ran off the end of the entries table");
  SerenityOS does not check.

`assignCodes_prefixFree`: whenever `assignCodes` succeeds, the codes are prefix-free — B.3
yields a prefix code or rejects.

## Decoding (B.4), `decode`

Bit by bit, as SerenityOS's `read_symbol_internal`: read one bit at a time into a code word;
after each bit, if a line has exactly that code, stop. For the OOB line return OOB; otherwise
read `RANGELEN` bits as an unsigned number `HTOFFSET` (most significant first) and return
`RANGELOW − HTOFFSET` for the lower range line and `RANGELOW + HTOFFSET` otherwise. Running
out of bits is `none`. The value is an unbounded `Int`; the 32-bit range check (hayro) is left
to the consumer. `decode_length_lt`: a successful decode consumes at least one bit.
-/

namespace JBIG2.Spec.Huffman

/-! ## Table model -/

/-- The kind of a table line (B.1, B.2 steps 5, 7, 9, 10). -/
inductive LineKind where
  /-- A normal line: values `rangeLow … rangeLow + 2^rangeLen − 1`. -/
  | normal
  /-- The lower range line: values `… rangeLow`, decoded as `rangeLow − offset`. -/
  | lower
  /-- The upper range line: values `rangeLow …`, decoded as `rangeLow + offset`. -/
  | upper
  /-- The out-of-band line. -/
  | oob
  deriving Repr, DecidableEq, Inhabited

/-- A table line (B.1): prefix length `PREFLEN`, range length `RANGELEN`, low value
`RANGELOW` and kind. For an OOB line the range fields are unused (0 by convention). -/
structure Line where
  /-- `PREFLEN`: the length of the line's code; 0 = the line has no code. -/
  prefLen : Nat
  /-- `RANGELEN`: the number of offset bits after the code (32 for lower/upper lines). -/
  rangeLen : Nat
  /-- `RANGELOW`: the low value (for the lower range line, the highest value it codes). -/
  rangeLow : Int
  /-- The kind of the line. -/
  kind : LineKind
  deriving Repr, DecidableEq, Inhabited

/-- A Huffman table: its lines, in the order of the standard or of the code table segment. -/
abbrev Table := List Line

/-- A table with its codes: each line that has a code, with the code's bits (MSB first). -/
abbrev CodedTable := List (Line × List Bool)

/-- `HTOOB`: the table has an out-of-band line. -/
def htoob (t : Table) : Bool := t.any (fun l => l.kind == .oob)

/-! ## B.3: assigning the prefix codes -/

/-- `LENCOUNT[i]`: how many prefix lengths equal `i`, with `LENCOUNT[0] = 0` (B.3 steps 1, 2). -/
def lenCount (ps : List Nat) (i : Nat) : Nat := if i = 0 then 0 else ps.count i

/-- `LENMAX`: the largest prefix length (B.3 step 2); 0 for an empty table. -/
def lenMax (ps : List Nat) : Nat := ps.foldl max 0

/-- `FIRSTCODE[n]` as a function of the prefix lengths (B.3 step 3a, unrolled). -/
def firstCode (ps : List Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (firstCode ps n + lenCount ps n) * 2

/-- B.3 step 3b for one `CURLEN`: walk the lines in order (`CURTEMP`); a line whose
`PREFLEN = CURLEN` gets `CURCODE`, which is then incremented. -/
def assignAtLen (curLen : Nat) : Nat → List (Line × Option Nat) → List (Line × Option Nat)
  | _, [] => []
  | c, (l, o) :: rest =>
    if l.prefLen = curLen then (l, some c) :: assignAtLen curLen (c + 1) rest
    else (l, o) :: assignAtLen curLen c rest

/-- B.3 step 3: `fuel` more iterations of the `CURLEN` loop, `firstPrev = FIRSTCODE[CURLEN−1]`. -/
def assignLoop (ps : List Nat) : (fuel curLen firstPrev : Nat) → List (Line × Option Nat) →
    List (Line × Option Nat)
  | 0, _, _, st => st
  | fuel + 1, curLen, firstPrev, st =>
    let first := (firstPrev + lenCount ps (curLen - 1)) * 2
    assignLoop ps fuel (curLen + 1) first (assignAtLen curLen first st)

/-- B.3 steps 1–3: every line with its numeric code `CODES[i]` (`none` when `PREFLEN = 0`). The
loop runs for `CURLEN = 1 … LENMAX`. -/
def assignPrefixCodes (t : Table) : List (Line × Option Nat) :=
  let ps := t.map (·.prefLen)
  assignLoop ps (lenMax ps) 1 0 (t.map (fun l => (l, none)))

/-- The `p` low bits of `c`, most significant first. -/
def codeBits : Nat → Nat → List Bool
  | 0, _ => []
  | p + 1, c => (c / 2 ^ p % 2 == 1) :: codeBits p c

/-- The longest prefix length accepted: 255, the largest `PREFLEN` an 8-bit `HTPS` field can
hold (B.2), as hayro-jbig2 (see the module doc, "Rejection rule"). -/
def maxPrefLen : Nat := 255

/-- Turns numeric codes into bit codes, dropping lines without a code, and rejects a code
longer than `maxPrefLen` or not fitting its length. -/
def finish : List (Line × Option Nat) → Option CodedTable
  | [] => some []
  | (_, none) :: rest => finish rest
  | (l, some c) :: rest =>
    if l.prefLen ≤ maxPrefLen ∧ c < 2 ^ l.prefLen then
      (finish rest).map ((l, codeBits l.prefLen c) :: ·)
    else none

/-- B.3: the codes of a table, or `none` when the prefix lengths are rejected. -/
def assignCodes (t : Table) : Option CodedTable := finish (assignPrefixCodes t)

/-- Neither code is a prefix of the other. -/
def NotPrefix (x y : Line × List Bool) : Prop := ¬ x.2 <+: y.2 ∧ ¬ y.2 <+: x.2

instance (x y : Line × List Bool) : Decidable (NotPrefix x y) :=
  inferInstanceAs (Decidable (¬ x.2 <+: y.2 ∧ ¬ y.2 <+: x.2))

/-- A prefix code: no code is a prefix of another (in particular all codes are distinct). -/
def PrefixFree (cs : CodedTable) : Prop := cs.Pairwise NotPrefix

instance (cs : CodedTable) : Decidable (PrefixFree cs) :=
  inferInstanceAs (Decidable (cs.Pairwise NotPrefix))

/-- Boolean check: B.3 accepts the table and its codes are prefix-free. -/
def isPrefixCode (t : Table) : Bool :=
  match assignCodes t with
  | some cs => decide (PrefixFree cs)
  | none => false

/-- `isPrefixCode` means what it says. -/
theorem isPrefixCode_iff (t : Table) :
    isPrefixCode t = true ↔ ∃ cs, assignCodes t = some cs ∧ PrefixFree cs := by
  unfold isPrefixCode
  cases assignCodes t with
  | none => simp
  | some cs => simp

/-! ## B.4: decoding -/

/-- The line whose code is exactly `code`, if any. -/
def lookup (t : CodedTable) (code : List Bool) : Option Line :=
  (t.find? (fun e => e.2 == code)).map (·.1)

/-- After the code of line `l`: OOB, or read `RANGELEN` bits as `HTOFFSET` and compute the
value (B.4). `none` when too few bits are left. -/
def readValue (l : Line) (bits : List Bool) : Option (Option Int × List Bool) :=
  if l.kind = .oob then some (none, bits)
  else if l.rangeLen ≤ bits.length then
    let off : Int := (bitsToNat 0 (bits.take l.rangeLen) : Nat)
    some (some (if l.kind = .lower then l.rangeLow - off else l.rangeLow + off),
      bits.drop l.rangeLen)
  else none

/-- B.4 bit by bit: `acc` holds the bits read so far; read one more and look the code up. -/
def decodeFrom (t : CodedTable) (acc : List Bool) : List Bool → Option (Option Int × List Bool)
  | [] => none
  | b :: rest =>
    match lookup t (acc ++ [b]) with
    | some l => readValue l rest
    | none => decodeFrom t (acc ++ [b]) rest

/-- Decodes one value with a coded table from a bit list (MSB first, as `JBIG2.bitsOf`).
`none`: no code matches before the bits run out, or the offset bits are missing;
`some (none, rest)`: OOB; `some (some v, rest)`: the value `v`; `rest` = the bits left. -/
def decode (t : CodedTable) (bits : List Bool) : Option (Option Int × List Bool) :=
  decodeFrom t [] bits

/-! ## Theorems: decoding consumes bits -/

/-- Reading a value never lengthens the bit list. -/
theorem readValue_length {l : Line} {bits rest : List Bool} {v : Option Int}
    (h : readValue l bits = some (v, rest)) : rest.length ≤ bits.length := by
  unfold readValue at h
  split at h
  · cases h; exact Nat.le_refl _
  · split at h
    · cases h; simp
    · cases h

/-- `decodeFrom` consumes at least one bit when it succeeds. -/
theorem decodeFrom_length (t : CodedTable) :
    ∀ (acc bits rest : List Bool) (v : Option Int),
      decodeFrom t acc bits = some (v, rest) → rest.length < bits.length := by
  intro acc bits
  induction bits generalizing acc with
  | nil => intro rest v h; simp [decodeFrom] at h
  | cons b bs ih =>
    intro rest v h
    simp only [decodeFrom] at h
    split at h
    · have := readValue_length h
      simp; omega
    · have := ih _ rest v h
      simp; omega

/-- A successful decode consumes at least one bit. -/
theorem decode_length_lt {t : CodedTable} {bits rest : List Bool} {v : Option Int}
    (h : decode t bits = some (v, rest)) : rest.length < bits.length :=
  decodeFrom_length t [] bits rest v h

/-! ## Theorems: B.3 yields a prefix code or rejects -/

section Bits

/-- The accumulator of `bitsToNat` is shifted by the length of the list. -/
theorem bitsToNat_acc (acc : Nat) (l : List Bool) :
    bitsToNat acc l = acc * 2 ^ l.length + bitsToNat 0 l := by
  induction l generalizing acc with
  | nil => simp [bitsToNat]
  | cons b l ih =>
    have h1 : bitsToNat acc (b :: l) = bitsToNat (2 * acc + (if b then 1 else 0)) l := rfl
    have h2 : bitsToNat 0 (b :: l) = bitsToNat (2 * 0 + (if b then 1 else 0)) l := rfl
    rw [h1, h2, ih, ih (2 * 0 + _)]
    simp only [List.length_cons, Nat.pow_succ]
    generalize 2 ^ l.length = X
    cases b <;> simp <;> grind

/-- A bit list of length `n` denotes a number below `2^n`. -/
theorem bitsToNat_lt (l : List Bool) : bitsToNat 0 l < 2 ^ l.length := by
  induction l with
  | nil => simp [bitsToNat]
  | cons b l ih =>
    have h2 : bitsToNat 0 (b :: l) = bitsToNat (2 * 0 + (if b then 1 else 0)) l := rfl
    rw [h2, bitsToNat_acc]
    simp only [List.length_cons, Nat.pow_succ]
    cases b <;> simp <;> omega

/-- `codeBits p c` has `p` bits. -/
theorem length_codeBits (p c : Nat) : (codeBits p c).length = p := by
  induction p with
  | zero => rfl
  | succ p ih => simp [codeBits, ih]

/-- `codeBits p c` denotes `c mod 2^p`. -/
theorem bitsToNat_codeBits (p c : Nat) : bitsToNat 0 (codeBits p c) = c % 2 ^ p := by
  induction p with
  | zero => simp [codeBits, bitsToNat, Nat.mod_one]
  | succ p ih =>
    have h2 : bitsToNat 0 (codeBits (p + 1) c) =
        bitsToNat (2 * 0 + (if (c / 2 ^ p % 2 == 1) then 1 else 0)) (codeBits p c) := rfl
    rw [h2, bitsToNat_acc, ih, length_codeBits, Nat.mod_pow_succ]
    have : c / 2 ^ p % 2 < 2 := Nat.mod_lt _ (by decide)
    have e : (if (c / 2 ^ p % 2 == 1) = true then 1 else 0) = c / 2 ^ p % 2 := by
      by_cases h : c / 2 ^ p % 2 = 1
      · simp [h]
      · simp [h]; omega
    rw [e, Nat.mul_comm, Nat.add_comm, Nat.mul_zero, Nat.zero_add]

/-- If the code of `(p, c)` is a prefix of the code of `(q, d)` (both fitting their lengths),
then `p ≤ q` and `c` is the top `p` bits of `d`. -/
theorem codeBits_prefix {p c q d : Nat} (hc : c < 2 ^ p) (hd : d < 2 ^ q)
    (h : codeBits p c <+: codeBits q d) : p ≤ q ∧ d / 2 ^ (q - p) = c := by
  have hl := h.length_le
  rw [length_codeBits, length_codeBits] at hl
  refine ⟨hl, ?_⟩
  obtain ⟨t, ht⟩ := h
  have hlen : t.length = q - p := by
    have := congrArg List.length ht
    simp [length_codeBits] at this; omega
  have hv := congrArg (bitsToNat 0) ht
  rw [bitsToNat_append, bitsToNat_acc, bitsToNat_codeBits, bitsToNat_codeBits,
    Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hd, hlen] at hv
  have hlt := bitsToNat_lt t
  rw [hlen] at hlt
  rw [← hv, Nat.mul_comm, Nat.mul_add_div (Nat.pos_of_ne_zero (by simp)),
    Nat.div_eq_of_lt hlt, Nat.add_zero]

end Bits

section Canon

/-- `seen` with the count of `p` incremented. -/
def bump (seen : Nat → Nat) (p : Nat) : Nat → Nat := fun q => if q = p then seen q + 1 else seen q

/-- The closed form of the codes after the `CURLEN` loop has run up to `n`: walking the lines
in order, a line with `1 ≤ PREFLEN ≤ n` gets `FIRSTCODE[PREFLEN] + (number of earlier lines
of the same length)`; `seen` counts the earlier lines per length. -/
def canonLe (ps : List Nat) (n : Nat) : (Nat → Nat) → List Line → List (Line × Option Nat)
  | _, [] => []
  | seen, l :: rest =>
    (l, if 1 ≤ l.prefLen ∧ l.prefLen ≤ n then some (firstCode ps l.prefLen + seen l.prefLen)
      else none) :: canonLe ps n (bump seen l.prefLen) rest

/-- One `CURLEN` pass of B.3 step 3b extends the closed form from `L − 1` to `L`. -/
theorem assignAtLen_canonLe (ps : List Nat) (L : Nat) (hL : 1 ≤ L) :
    ∀ (rest : List Line) (seen : Nat → Nat) (c : Nat), c = firstCode ps L + seen L →
      assignAtLen L c (canonLe ps (L - 1) seen rest) = canonLe ps L seen rest := by
  intro rest
  induction rest with
  | nil => intro seen c _; rfl
  | cons l rest ih =>
    intro seen c hc
    simp only [canonLe, assignAtLen]
    by_cases hp : l.prefLen = L
    · simp only [hp, ↓reduceIte, Nat.le_refl, and_true, hL]
      rw [ih (bump seen L) (c + 1) (by simp [bump]; omega), hc]
    · simp only [hp, ↓reduceIte]
      rw [ih (bump seen l.prefLen) c (by simp [bump, Ne.symm hp]; exact hc)]
      have : (1 ≤ l.prefLen ∧ l.prefLen ≤ L - 1) ↔ (1 ≤ l.prefLen ∧ l.prefLen ≤ L) := by omega
      simp only [this]

/-- Before the loop no line has a code: the closed form at 0. -/
theorem map_none_canonLe (ps : List Nat) :
    ∀ (rest : List Line) (seen : Nat → Nat),
      rest.map (fun l => (l, (none : Option Nat))) = canonLe ps 0 seen rest := by
  intro rest
  induction rest with
  | nil => intro _; rfl
  | cons l rest ih =>
    intro seen
    simp only [List.map_cons, canonLe]
    rw [← ih]
    have : ¬ (1 ≤ l.prefLen ∧ l.prefLen ≤ 0) := by omega
    simp only [this, ↓reduceIte]

/-- The `CURLEN` loop computes the closed form `canonLe`. -/
theorem assignLoop_canonLe (ps : List Nat) (t : List Line) :
    ∀ (fuel L : Nat), 1 ≤ L →
      assignLoop ps fuel L (firstCode ps (L - 1)) (canonLe ps (L - 1) (fun _ => 0) t) =
        canonLe ps (L - 1 + fuel) (fun _ => 0) t := by
  intro fuel
  induction fuel with
  | zero => intro L _; rfl
  | succ fuel ih =>
    intro L hL
    simp only [assignLoop]
    have hf : (firstCode ps (L - 1) + lenCount ps (L - 1)) * 2 = firstCode ps L := by
      obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩
      rfl
    rw [hf, assignAtLen_canonLe ps L hL t (fun _ => 0) _ (by simp)]
    have := ih (L + 1) (by omega)
    simp only [Nat.add_sub_cancel] at this
    rw [this]
    congr 1
    omega

/-- B.3 steps 1–3 equal the closed form `canonLe` up to `LENMAX`. -/
theorem assignPrefixCodes_eq (t : Table) :
    assignPrefixCodes t =
      canonLe (t.map (·.prefLen)) (lenMax (t.map (·.prefLen))) (fun _ => 0) t := by
  unfold assignPrefixCodes
  simp only
  rw [map_none_canonLe (t.map (·.prefLen)) t (fun _ => 0)]
  have := assignLoop_canonLe (t.map (·.prefLen)) t (lenMax (t.map (·.prefLen))) 1 (by omega)
  simpa [firstCode] using this

/-- `FIRSTCODE` at least doubles from one length to the next. -/
theorem firstCode_double (ps : List Nat) (n : Nat) : 2 * firstCode ps n ≤ firstCode ps (n + 1) := by
  simp only [firstCode]; rw [Nat.mul_comm]; exact Nat.mul_le_mul_right 2 (Nat.le_add_right _ _)

/-- The key inequality of canonical codes: everything of length `> a` starts after all codes
of length `a`, scaled. -/
theorem firstCode_ge (ps : List Nat) (a : Nat) :
    ∀ k, (firstCode ps a + lenCount ps a) * 2 ^ (k + 1) ≤ firstCode ps (a + k + 1) := by
  intro k
  induction k with
  | zero => simp [firstCode]
  | succ k ih =>
    have := firstCode_double ps (a + k + 1)
    rw [Nat.pow_succ, ← Nat.mul_assoc]
    have e : a + (k + 1) + 1 = a + k + 1 + 1 := by omega
    rw [e]; omega

/-- Numeric form of "the code `(p, c)` is a prefix of the code `(q, d)`". -/
def NumPrefix (p c q d : Nat) : Prop := p ≤ q ∧ d / 2 ^ (q - p) = c

/-- The pair relation proved for the numeric codes of `canonLe`. -/
def NumOK (x y : Line × Option Nat) : Prop :=
  ∀ c d, x.2 = some c → y.2 = some d →
    ¬ NumPrefix x.1.prefLen c y.1.prefLen d ∧ ¬ NumPrefix y.1.prefLen d x.1.prefLen c

/-- Counting prefix lengths in a list of lines. -/
abbrev cnt (q : Nat) (ls : List Line) : Nat := (ls.map (·.prefLen)).count q

/-- `cnt` of a cons. -/
theorem cnt_cons (q : Nat) (l : Line) (ls : List Line) :
    cnt q (l :: ls) = cnt q ls + if l.prefLen = q then 1 else 0 := by
  simp [cnt, List.count_cons]

/-- An entry with a code in the closed form: its code is `FIRSTCODE[PREFLEN] + r`, `r` ranging over the lines of that length still to come. -/
theorem mem_canonLe (ps : List Nat) (n : Nat) :
    ∀ (rest : List Line) (seen : Nat → Nat) (y : Line × Option Nat) (d : Nat),
      y ∈ canonLe ps n seen rest → y.2 = some d →
      1 ≤ y.1.prefLen ∧ ∃ r, d = firstCode ps y.1.prefLen + r ∧ seen y.1.prefLen ≤ r ∧
        r < seen y.1.prefLen + cnt y.1.prefLen rest := by
  intro rest
  induction rest with
  | nil => intro _ _ _ h; simp [canonLe] at h
  | cons l rest ih =>
    intro seen y d hy hd
    simp only [canonLe, List.mem_cons] at hy
    rcases hy with rfl | hy
    · simp only at hd
      split at hd
      · rename_i hc
        cases hd
        refine ⟨hc.1, seen l.prefLen, rfl, Nat.le_refl _, ?_⟩
        rw [cnt_cons]; simp
      · cases hd
    · obtain ⟨h1, r, hr, h2, h3⟩ := ih _ y d hy hd
      refine ⟨h1, r, hr, ?_, ?_⟩
      · simp only [bump] at h2; split at h2 <;> omega
      · simp only [bump] at h3; rw [cnt_cons]; split at h3 <;> split <;> omega

/-- The numeric codes of the closed form are pairwise non-prefix, given the per-length count invariant. -/
theorem canonLe_pairwise (ps : List Nat) (n : Nat) (rest : List Line) (seen : Nat → Nat)
    (hinv : ∀ q, 1 ≤ q → seen q + cnt q rest = lenCount ps q) :
    (canonLe ps n seen rest).Pairwise NumOK := by
  induction rest generalizing seen with
  | nil => exact List.Pairwise.nil
  | cons l rest ih =>
    simp only [canonLe]
    refine List.pairwise_cons.mpr ⟨?_, ih (bump seen l.prefLen) ?_⟩
    · intro y hy c d hc hd
      simp only at hc
      split at hc
      · rename_i hp
        cases hc
        obtain ⟨hq1, r, hr, h2, h3⟩ := mem_canonLe ps n rest _ y d hy hd
        have hinvp := hinv l.prefLen hp.1
        rw [cnt_cons] at hinvp; simp only [↓reduceIte] at hinvp
        generalize y.1.prefLen = q at hq1 hr h2 h3 ⊢
        generalize l.prefLen = p at hp hinvp h2 h3 ⊢
        simp only [NumPrefix]
        by_cases hpq : p = q
        · subst hpq
          simp only [bump, ↓reduceIte] at h2
          simp only [Nat.le_refl, Nat.sub_self, Nat.pow_zero, Nat.div_one, true_and]
          constructor <;> omega
        · rcases Nat.lt_or_gt_of_ne hpq with hlt | hlt
          · -- p < q: d / 2^(q-p) > c
            refine ⟨?_, by omega⟩
            intro ⟨_, hdiv⟩
            have key := firstCode_ge ps p (q - p - 1)
            have e : p + (q - p - 1) + 1 = q := by omega
            have e2 : q - p - 1 + 1 = q - p := by omega
            rw [e, e2] at key
            have : firstCode ps p + lenCount ps p ≤ d / 2 ^ (q - p) :=
              (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero (by simp))).mpr (by omega)
            omega
          · -- q < p: c / 2^(p-q) > d
            refine ⟨by omega, ?_⟩
            intro ⟨_, hdiv⟩
            have hinvq := hinv q hq1
            rw [cnt_cons] at hinvq
            simp only [bump, Ne.symm hpq, ↓reduceIte] at h3 hinvq
            have key := firstCode_ge ps q (p - q - 1)
            have e : q + (p - q - 1) + 1 = p := by omega
            have e2 : p - q - 1 + 1 = p - q := by omega
            rw [e, e2] at key
            have : firstCode ps q + lenCount ps q ≤ (firstCode ps p + seen p) / 2 ^ (p - q) :=
              (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero (by simp))).mpr (by omega)
            omega
      · cases hc
    · intro q hq
      have := hinv q hq
      rw [cnt_cons] at this
      simp only [bump]
      split <;> split at this <;> omega

/-- Every coded line output by `finish` comes from a line whose numeric code fits its length. -/
theorem mem_finish :
    ∀ (z : List (Line × Option Nat)) (out : CodedTable) (y : Line × List Bool),
      finish z = some out → y ∈ out →
      ∃ e ∈ z, ∃ d, e.2 = some d ∧ d < 2 ^ e.1.prefLen ∧ y = (e.1, codeBits e.1.prefLen d) := by
  intro z
  induction z with
  | nil => intro out y h hy; simp [finish] at h; subst h; simp at hy
  | cons e rest ih =>
    intro out y h hy
    obtain ⟨l, o⟩ := e
    cases o with
    | none =>
      obtain ⟨e', he', rest'⟩ := ih out y h hy
      exact ⟨e', List.mem_cons_of_mem _ he', rest'⟩
    | some c =>
      simp only [finish] at h
      split at h
      · rename_i hfit
        cases hr : finish rest with
        | none => rw [hr] at h; cases h
        | some out' =>
          rw [hr] at h; cases h
          simp only [List.mem_cons] at hy
          rcases hy with rfl | hy
          · exact ⟨(l, some c), by simp, c, rfl, hfit.2, rfl⟩
          · obtain ⟨e', he', rest'⟩ := ih out' y hr hy
            exact ⟨e', List.mem_cons_of_mem _ he', rest'⟩
      · cases h

/-- `finish` turns pairwise non-prefix numeric codes into a prefix-free coded table. -/
theorem finish_prefixFree :
    ∀ (z : List (Line × Option Nat)) (out : CodedTable),
      z.Pairwise NumOK → finish z = some out → PrefixFree out := by
  intro z
  induction z with
  | nil => intro out _ h; simp [finish] at h; subst h; exact List.Pairwise.nil
  | cons e rest ih =>
    intro out hz h
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hz
    obtain ⟨l, o⟩ := e
    cases o with
    | none => exact ih out htail h
    | some c =>
      simp only [finish] at h
      split at h
      · rename_i hfit
        cases hr : finish rest with
        | none => rw [hr] at h; cases h
        | some out' =>
          rw [hr] at h; cases h
          refine List.pairwise_cons.mpr ⟨?_, ih out' htail hr⟩
          intro y hy
          obtain ⟨e', he', d, hd, hdlt, rfl⟩ := mem_finish rest out' y hr hy
          obtain ⟨n1, n2⟩ := hhead e' he' c d rfl hd
          refine ⟨fun hp => n1 ?_, fun hp => n2 ?_⟩
          · exact codeBits_prefix hfit.2 hdlt hp
          · exact codeBits_prefix hdlt hfit.2 hp
      · cases h

/-- **B.3 yields a prefix code or rejects** (C4, second part): whenever the code assignment
accepts a table, no code is a prefix of another. -/
theorem assignCodes_prefixFree {t : Table} {cs : CodedTable} (h : assignCodes t = some cs) :
    PrefixFree cs := by
  unfold assignCodes at h
  rw [assignPrefixCodes_eq] at h
  refine finish_prefixFree _ cs (canonLe_pairwise _ _ t _ ?_) h
  intro q hq
  simp [lenCount, Nat.ne_of_gt hq, cnt]

end Canon

end JBIG2.Spec.Huffman
