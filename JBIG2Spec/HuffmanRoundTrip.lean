import JBIG2Spec.HuffmanEquiv
import JBIG2Spec.MmrEquiv
import JBIG2Encode.Huffman

/-!
# C4, second half: Huffman decoding inverts encoding (Plan.md §4 C4, §5.1, §5.3)

The reference encoder `JBIG2.Encode.Huffman.encode` (`JBIG2Encode/Huffman.lean`) against the
bit-by-bit decoder of B.4 (`JBIG2.Spec.Huffman.decode`) and, through C4's first half
(`JBIG2.Spec.HuffmanEquiv.c4_huffman_fast_eq`), the table-driven decoder
`JBIG2.Huffman.FastTable.decode` (T.88 Annex B.3, B.4).

* `c4_huffman_roundTrip` (headline): for every table `t` that B.3 accepts
  (`assignCodes t = some cs`), every value or OOB `v` that `encode cs v` codes as `bits`, and
  every continuation `rest`, `decode cs (bits ++ rest) = some (v, rest)` (`decode_encode`:
  no continuation).
* `c4_huffman_fast_roundTrip`: the same for the fast decoder on any bit reader whose remaining
  bits are `bits ++ rest`; `c4_huffman_fast_roundTrip_bytes`: on the bytes
  `packBits bits ++ tail`, it returns `v` and leaves the padding zeros and `tail`.
* `decodeSeq_encodeSeq`, `decodeSeq_encodeMany`: sequences of values.
* What `encode` covers: `encode_eq_none_iff` (it fails exactly when no coded line codes the
  value), `encode_isSome_of_line` (every line with `PREFLEN ≥ 1` of an accepted table codes
  its values, `offsetFor`), `encode_isSome_of_chain` (a contiguous run of normal lines codes
  an interval), and per standard table **`tableBn_complete`**: every value in the table's
  range — `[lo, hi]` below — is encoded, and OOB is encoded exactly for B.2, B.3, B.8, B.9,
  B.10 (`tableBn_oob`; `tableBn_noOob`: the others never code OOB). With `M = 2^32 − 1` (the 32-bit offset of a lower/upper line):

  | table | values | table | values | table | values |
  |---|---|---|---|---|---|
  | B.1 | `0 … 65808+M` | B.6 | `−2049−M … 2048+M` | B.11 | `1 … 141+M` |
  | B.2 | `0 … 75+M` | B.7 | `−1025−M … 2048+M` | B.12 | `1 … 73+M` |
  | B.3 | `−257−M … 75+M` | B.8 | `−16−M … 1670+M` | B.13 | `1 … 141+M` |
  | B.4 | `1 … 76+M` | B.9 | `−32−M … 3339+M` | B.14 | `−2 … 2` |
  | B.5 | `−256−M … 76+M` | B.10 | `−22−M … 4166+M` | B.15 | `−25−M … 25+M` |

  Outside these ranges no line codes a value (the decoder can never return one), which the
  `#guard`s of `JBIG2Encode/Huffman.lean` sample.
-/

namespace JBIG2.Spec.HuffmanRoundTrip

open JBIG2 JBIG2.Spec.Huffman JBIG2.Spec.HuffmanEquiv JBIG2.Encode.Huffman

/-! ## What `encode` returns -/

/-- A successful `encode` used an entry of the table that codes the value. -/
theorem encode_sound {cs : CodedTable} {v : Option Int} {bits : List Bool}
    (h : encode cs v = some bits) : ∃ e ∈ cs, entryBits v e = some bits :=
  List.exists_of_findSome?_eq_some h

/-- `encode` fails exactly when no entry of the table codes the value. -/
theorem encode_eq_none_iff {cs : CodedTable} {v : Option Int} :
    encode cs v = none ↔ ∀ e ∈ cs, entryBits v e = none :=
  List.findSome?_eq_none_iff

/-- The offset of a line that codes a value fits the line's range length and gives the
value back as the decoder computes it. -/
theorem offsetFor_spec {l : Line} {x : Int} {o : Nat} (h : offsetFor l x = some o) :
    l.kind ≠ .oob ∧ o < 2 ^ l.rangeLen ∧
      (if l.kind = .lower then l.rangeLow - (o : Int) else l.rangeLow + (o : Int)) = x := by
  unfold offsetFor at h
  have hp : ((2 ^ l.rangeLen : Nat) : Int) = (2 : Int) ^ l.rangeLen := by simp
  split at h
  · cases h
  · rename_i hk
    split at h
    · rename_i hc
      cases h
      refine ⟨by simp [hk], ?_, ?_⟩
      · rw [← hp] at hc; omega
      · simp only [hk, ↓reduceIte]; omega
    · cases h
  all_goals
    rename_i hk
    split at h
    · rename_i hc
      cases h
      refine ⟨by simp [hk], ?_, ?_⟩
      · rw [← hp] at hc; omega
      · simp only [hk, reduceCtorEq, ↓reduceIte]; omega
    · cases h

/-- The decoder's range step reads back an offset written by the encoder. -/
theorem readValue_offset {l : Line} {x : Int} {o : Nat} (h : offsetFor l x = some o)
    (rest : List Bool) : readValue l (codeBits l.rangeLen o ++ rest) = some (some x, rest) := by
  obtain ⟨hk, ho, hv⟩ := offsetFor_spec h
  unfold readValue
  have hl : (codeBits l.rangeLen o).length = l.rangeLen := length_codeBits _ _
  have hle : l.rangeLen ≤ (codeBits l.rangeLen o ++ rest).length := by simp [hl]
  simp only [hk, ↓reduceIte, hle, List.take_left' hl, List.drop_left' hl, bitsToNat_codeBits,
    Nat.mod_eq_of_lt ho, hv]

/-- Every entry of a coded table produced by B.3 has a non-empty code. -/
theorem code_ne_nil {t : Table} {cs : CodedTable} (h : assignCodes t = some cs)
    {e : Line × List Bool} (he : e ∈ cs) : e.2 ≠ [] := by
  have := ((assignCodes_wellCoded h).2 e he).1
  intro hn; rw [hn] at this; simp at this

/-! ## The round trip against the specification -/

/-- **C4, decode inverts encode** (Plan.md §4, second half of C4): for every table `t` that
the code assignment of B.3 accepts, with codes `cs`, every value or OOB `v` that the encoder
codes as `bits`, and any bits `rest` that follow, the bit-by-bit decoder of B.4 returns
exactly `v` and leaves exactly `rest`. -/
theorem c4_huffman_roundTrip {t : Table} {cs : CodedTable} (h : assignCodes t = some cs)
    {v : Option Int} {bits : List Bool} (he : encode cs v = some bits) (rest : List Bool) :
    decode cs (bits ++ rest) = some (v, rest) := by
  obtain ⟨⟨l, c⟩, hm, hb⟩ := encode_sound he
  have hpf := assignCodes_prefixFree h
  have hc : c ≠ [] := code_ne_nil h hm
  cases v with
  | none =>
    simp only [entryBits] at hb
    split at hb
    · rename_i hk
      cases hb
      rw [decode_of_mem hpf hm hc]
      simp [readValue, hk]
    · cases hb
  | some x =>
    simp only [entryBits] at hb
    obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp hb
    rw [List.append_assoc, decode_of_mem hpf hm hc]
    exact readValue_offset ho rest

/-- The round trip with nothing after the code. -/
theorem decode_encode {t : Table} {cs : CodedTable} (h : assignCodes t = some cs)
    {v : Option Int} {bits : List Bool} (he : encode cs v = some bits) :
    decode cs bits = some (v, []) := by
  have := c4_huffman_roundTrip h he []
  rwa [List.append_nil] at this

/-- **Sequences**: decoding one value per table (`decodeSeq`) inverts `encodeSeq`, whatever
follows, when every table was accepted by B.3. -/
theorem decodeSeq_encodeSeq :
    ∀ (xs : List (CodedTable × Option Int)), (∀ p ∈ xs, ∃ t, assignCodes t = some p.1) →
      ∀ {bits : List Bool}, encodeSeq xs = some bits → ∀ rest : List Bool,
        decodeSeq (xs.map (·.1)) (bits ++ rest) = some (xs.map (·.2)) := by
  intro xs
  induction xs with
  | nil => intro _ bits _ rest; rfl
  | cons p xs ih =>
    intro hx bits he rest
    obtain ⟨cs, v⟩ := p
    simp only [encodeSeq] at he
    split at he
    · rename_i b r hb hr
      cases he
      obtain ⟨t, ht⟩ := hx (cs, v) (by simp)
      simp only [List.map_cons, decodeSeq]
      rw [List.append_assoc, c4_huffman_roundTrip ht hb]
      simp only
      rw [ih (fun q hq => hx q (List.mem_cons_of_mem _ hq)) hr rest]
      rfl
    · cases he

/-- Many values with one table accepted by B.3: `decodeSeq` with the table repeated reads
them all back. -/
theorem decodeSeq_encodeMany {t : Table} {cs : CodedTable} (h : assignCodes t = some cs)
    {vs : List (Option Int)} {bits : List Bool} (he : encodeMany cs vs = some bits)
    (rest : List Bool) : decodeSeq (List.replicate vs.length cs) (bits ++ rest) = some vs := by
  have := decodeSeq_encodeSeq (vs.map fun v => (cs, v))
    (fun p hp => by
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hp
      exact ⟨t, h⟩) he rest
  have e1 : ∀ ws : List (Option Int), ((ws.map fun v => (cs, v)).map (·.1)) =
      List.replicate ws.length cs := by
    intro ws; induction ws with
    | nil => rfl
    | cons w ws ih => simp only [List.map_cons, List.length_cons, List.replicate_succ, ih]
  have e2 : ∀ ws : List (Option Int), ((ws.map fun v => (cs, v)).map (·.2)) = ws := by
    intro ws; induction ws with
    | nil => rfl
    | cons w ws ih => simp only [List.map_cons, ih]
  rwa [e1, e2] at this

/-! ## The round trip against the fast decoder -/

/-- **C4, the fast decoder inverts the encoder**: for every table accepted by B.3 and every
bit reader `b` whose remaining bits are the encoder's `bits` followed by `rest`, the
table-driven decoder returns `v` and a reader with exactly `rest` left (same buffer, end and
stage). By `c4_huffman_fast_rel` and `c4_huffman_roundTrip`. -/
theorem c4_huffman_fast_roundTrip {t : Table} {cs : CodedTable} (h : assignCodes t = some cs)
    {v : Option Int} {bits : List Bool} (he : encode cs v = some bits) {rest : List Bool}
    (b : JBIG2.BitReader) (hb : b.remBits = bits ++ rest) :
    ∃ b', (JBIG2.Huffman.FastTable.ofCoded cs).decode b = .ok (v, b') ∧ b'.remBits = rest ∧
      b'.data = b.data ∧ b'.stop = b.stop ∧ b'.stage = b.stage := by
  have hr := c4_huffman_fast_rel h b
  rw [hb, c4_huffman_roundTrip h he rest] at hr
  exact hr

/-- **C4, through bytes**: the fast decoder on a bit reader over the packed encoding
(`encodeBytes bits`, zero-padded to a byte) followed by any bytes `tail` returns `v` and
leaves the padding zeros, then `tail`. -/
theorem c4_huffman_fast_roundTrip_bytes {t : Table} {cs : CodedTable}
    (h : assignCodes t = some cs) {v : Option Int} {bits : List Bool}
    (he : encode cs v = some bits) (tail : List UInt8) (s : Stage) :
    ∃ b', (JBIG2.Huffman.FastTable.ofCoded cs).decode
        (JBIG2.BitReader.ofByteArray (pack (encodeBytes bits ++ tail)) s) = .ok (v, b') ∧
      b'.remBits = List.replicate ((8 - bits.length % 8) % 8) false ++ bitsOfList tail := by
  have hb : (JBIG2.BitReader.ofByteArray (pack (encodeBytes bits ++ tail)) s).remBits =
      bits ++ (List.replicate ((8 - bits.length % 8) % 8) false ++ bitsOfList tail) := by
    rw [JBIG2.BitReader.remBits_ofByteArray, bitsOfList_append, encodeBytes,
      JBIG2.Spec.MmrEquiv.bitsOfList_packBits _ _ (Nat.le_refl _), List.append_assoc]
  obtain ⟨b', h1, h2, -⟩ := c4_huffman_fast_roundTrip h he _ hb
  exact ⟨b', h1, h2⟩

/-! ## What `encode` covers -/

/-- Every line with `PREFLEN ≥ 1` of a table accepted by B.3 has an entry in the coded
table. -/
theorem mem_assignCodes {t : Table} {cs : CodedTable} (h : assignCodes t = some cs)
    {l : Line} (hl : l ∈ t) (hp : 1 ≤ l.prefLen) : ∃ c, (l, c) ∈ cs := by
  have hmax : ∀ (ps : List Nat) (acc : Nat), acc ≤ ps.foldl max acc ∧
      ∀ p ∈ ps, p ≤ ps.foldl max acc := by
    intro ps
    induction ps with
    | nil => intro acc; simp
    | cons q ps ih =>
      intro acc
      obtain ⟨h1, h2⟩ := ih (max acc q)
      refine ⟨by simp only [List.foldl_cons]; omega, ?_⟩
      intro p hp
      simp only [List.mem_cons] at hp
      simp only [List.foldl_cons]
      rcases hp with rfl | hp
      · omega
      · exact h2 p hp
  have hle : l.prefLen ≤ lenMax (t.map (·.prefLen)) :=
    (hmax _ 0).2 _ (List.mem_map.mpr ⟨l, hl, rfl⟩)
  -- the closed form gives `l` a numeric code
  have hcanon : ∀ (n : Nat) (ls : List Line) (seen : Nat → Nat), l ∈ ls → l.prefLen ≤ n →
      ∃ c, (l, some c) ∈ canonLe (t.map (·.prefLen)) n seen ls := by
    intro n ls
    induction ls with
    | nil => intro _ h; simp at h
    | cons l' ls ih =>
      intro seen hm hn
      simp only [List.mem_cons] at hm
      rcases hm with rfl | hm
      · refine ⟨firstCode (t.map (·.prefLen)) l.prefLen + seen l.prefLen, ?_⟩
        simp only [canonLe, hp, hn, and_self, ↓reduceIte]
        exact List.mem_cons_self
      · obtain ⟨c, hc⟩ := ih _ hm hn
        exact ⟨c, List.mem_cons_of_mem _ hc⟩
  -- `finish` keeps every numeric code
  have hfin : ∀ (z : List (Line × Option Nat)) (out : CodedTable) (c : Nat),
      finish z = some out → (l, some c) ∈ z → (l, codeBits l.prefLen c) ∈ out := by
    intro z
    induction z with
    | nil => intro _ _ _ h; simp at h
    | cons e z ih =>
      intro out c hf hm
      obtain ⟨l', o⟩ := e
      cases o with
      | none =>
        simp only [List.mem_cons, Prod.mk.injEq, reduceCtorEq, and_false, false_or] at hm
        exact ih out c hf hm
      | some c' =>
        simp only [finish] at hf
        split at hf
        · cases hr : finish z with
          | none => rw [hr] at hf; cases hf
          | some out' =>
            rw [hr] at hf; cases hf
            simp only [List.mem_cons, Prod.mk.injEq, Option.some.injEq] at hm
            rcases hm with ⟨rfl, rfl⟩ | hm
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (ih out' c hr hm)
        · cases hf
  obtain ⟨c, hc⟩ := hcanon _ t (fun _ => 0) hl hle
  unfold assignCodes at h
  rw [assignPrefixCodes_eq] at h
  exact ⟨_, hfin _ cs c h hc⟩

/-- **Every coded line codes its values**: if a line with `PREFLEN ≥ 1` of a table accepted
by B.3 codes `x` (`offsetFor`), the encoder codes `x`. -/
theorem encode_isSome_of_line {t : Table} {cs : CodedTable} (h : assignCodes t = some cs)
    {l : Line} (hl : l ∈ t) (hp : 1 ≤ l.prefLen) {x : Int} (hx : (offsetFor l x).isSome) :
    (encode cs (some x)).isSome := by
  obtain ⟨c, hc⟩ := mem_assignCodes h hl hp
  cases he : encode cs (some x) with
  | some _ => rfl
  | none =>
    have := encode_eq_none_iff.mp he _ hc
    simp only [entryBits, Option.map_eq_none_iff] at this
    rw [this] at hx; cases hx

/-- An OOB line with `PREFLEN ≥ 1` of a table accepted by B.3 makes OOB codable. -/
theorem encode_oob_isSome {t : Table} {cs : CodedTable} (h : assignCodes t = some cs)
    {l : Line} (hl : l ∈ t) (hp : 1 ≤ l.prefLen) (hk : l.kind = .oob) :
    (encode cs none).isSome := by
  obtain ⟨c, hc⟩ := mem_assignCodes h hl hp
  cases he : encode cs none with
  | some _ => rfl
  | none =>
    have := encode_eq_none_iff.mp he _ hc
    simp [entryBits, hk] at this

/-- An `if` whose condition holds and whose branch is `some`. -/
private theorem isSome_ite {c : Prop} [Decidable c] (hc : c) (a : Nat) :
    (if c then some a else none).isSome = true := by simp [hc]

/-- The normal lines of a table, read in order and skipping the other kinds, have
`PREFLEN ≥ 1` and cover `[lo, hi)` contiguously: each starts where the previous ended. -/
def chain : Int → Int → List Line → Bool
  | lo, hi, [] => decide (lo = hi)
  | lo, hi, l :: ls =>
    if l.kind = .normal then
      decide (1 ≤ l.prefLen) && decide (l.rangeLow = lo) && chain (lo + 2 ^ l.rangeLen) hi ls
    else chain lo hi ls

/-- A contiguous run of normal lines codes every value of its interval. -/
theorem chain_covers :
    ∀ (ls : List Line) (lo hi : Int), chain lo hi ls = true → ∀ x, lo ≤ x → x < hi →
      ∃ l ∈ ls, 1 ≤ l.prefLen ∧ (offsetFor l x).isSome := by
  intro ls
  induction ls with
  | nil => intro lo hi hc x h1 h2; simp [chain] at hc; omega
  | cons l ls ih =>
    intro lo hi hc x h1 h2
    simp only [chain] at hc
    split at hc
    · rename_i hk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨hp, hlo⟩, hc⟩ := hc
      by_cases hx : x < lo + 2 ^ l.rangeLen
      · refine ⟨l, List.mem_cons_self, hp, ?_⟩
        simp only [offsetFor, hk]
        exact isSome_ite (by omega) _
      · obtain ⟨l', hl', hp', ho⟩ := ih _ hi hc x (by omega) h2
        exact ⟨l', List.mem_cons_of_mem _ hl', hp', ho⟩
    · obtain ⟨l', hl', hp', ho⟩ := ih lo hi hc x h1 h2
      exact ⟨l', List.mem_cons_of_mem _ hl', hp', ho⟩

/-- **A contiguous run of normal lines is codable**: for a table accepted by B.3 whose normal
lines chain from `lo` to `hi`, the encoder codes every value in `[lo, hi)`. -/
theorem encode_isSome_of_chain {t : Table} {cs : CodedTable} (h : assignCodes t = some cs)
    {lo hi : Int} (hc : chain lo hi t = true) {x : Int} (h1 : lo ≤ x) (h2 : x < hi) :
    (encode cs (some x)).isSome := by
  obtain ⟨l, hl, hp, ho⟩ := chain_covers t lo hi hc x h1 h2
  exact encode_isSome_of_line h hl hp ho

/-- Shape of a standard table, from which its completeness follows: normal lines chaining
from `lo` to `hi`; the lower line, if any, is `⟨_, 32, lo − 1, lower⟩`; the upper line, if
any, is `⟨_, 32, hi, upper⟩` (both with `PREFLEN ≥ 1`). -/
theorem complete_of_shape {t : Table} {cs : CodedTable} (h : assignCodes t = some cs)
    {lo hi : Int} (hc : chain lo hi t = true) (lower upper : Option Nat)
    (hlow : ∀ p, lower = some p → 1 ≤ p ∧ (⟨p, 32, lo - 1, .lower⟩ : Line) ∈ t)
    (hup : ∀ p, upper = some p → 1 ≤ p ∧ (⟨p, 32, hi, .upper⟩ : Line) ∈ t) (x : Int)
    (h1 : (if lower.isSome then lo - 2 ^ 32 else lo) ≤ x)
    (h2 : x < (if upper.isSome then hi + 2 ^ 32 else hi)) :
    (encode cs (some x)).isSome := by
  by_cases hx1 : x < lo
  · cases hlw : lower with
    | none => rw [hlw] at h1; simp at h1; omega
    | some p =>
      rw [hlw] at h1; simp at h1
      obtain ⟨hp, hm⟩ := hlow p hlw
      refine encode_isSome_of_line h hm hp ?_
      simp only [offsetFor]
      exact isSome_ite (by simp; omega) _
  · by_cases hx2 : hi ≤ x
    · cases hu : upper with
      | none => rw [hu] at h2; simp at h2; omega
      | some p =>
        rw [hu] at h2; simp at h2
        obtain ⟨hp, hm⟩ := hup p hu
        refine encode_isSome_of_line h hm hp ?_
        simp only [offsetFor]
        exact isSome_ite (by simp; omega) _
    · exact encode_isSome_of_chain h hc (by omega) (by omega)

/-- Every entry of a coded table produced by B.3 is a line of the table. -/
theorem line_mem_of_assignCodes {t : Table} {cs : CodedTable} (h : assignCodes t = some cs)
    {e : Line × List Bool} (he : e ∈ cs) : e.1 ∈ t := by
  have hc : ∀ (ps : List Nat) (n : Nat) (ls : List Line) (seen : Nat → Nat)
      (y : Line × Option Nat), y ∈ canonLe ps n seen ls → y.1 ∈ ls := by
    intro ps n ls
    induction ls with
    | nil => intro _ y hy; simp [canonLe] at hy
    | cons l ls ih =>
      intro seen y hy
      simp only [canonLe, List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih _ y hy)
  unfold assignCodes at h
  rw [assignPrefixCodes_eq] at h
  obtain ⟨e', he', -, -, -, rfl⟩ := mem_finish _ cs e h he
  exact hc _ _ t _ e' he'

/-- A table without an OOB line does not code OOB. -/
theorem encode_none_of_noOob {t : Table} {cs : CodedTable} (h : assignCodes t = some cs)
    (ht : ∀ l ∈ t, l.kind ≠ .oob) : encode cs none = none := by
  refine encode_eq_none_iff.mpr fun e he => ?_
  have := ht _ (line_mem_of_assignCodes h he)
  simp [entryBits, this]

/-- **Completeness of B.1**: the encoder codes every value in
`0 … 65808 + (2^32 − 1)`. -/
theorem tableB1_complete {cs : CodedTable} (h : assignCodes tableB1 = some cs) (x : Int)
    (h1 : 0 ≤ x) (h2 : x ≤ 65808 + (2 ^ 32 - 1)) : (encode cs (some x)).isSome :=
  complete_of_shape h (lo := 0) (hi := 65808) (by decide +kernel) none (some 3)
    (by simp) (by intro p hp; cases hp; decide) x (by simp; omega) (by simp; omega)

/-- B.1 does not code OOB (HTOOB = 0). -/
theorem tableB1_noOob {cs : CodedTable} (h : assignCodes tableB1 = some cs) :
    encode cs none = none :=
  encode_none_of_noOob h (by decide)

/-- **Completeness of B.2**: the encoder codes every value in
`0 … 75 + (2^32 − 1)`. -/
theorem tableB2_complete {cs : CodedTable} (h : assignCodes tableB2 = some cs) (x : Int)
    (h1 : 0 ≤ x) (h2 : x ≤ 75 + (2 ^ 32 - 1)) : (encode cs (some x)).isSome :=
  complete_of_shape h (lo := 0) (hi := 75) (by decide +kernel) none (some 6)
    (by simp) (by intro p hp; cases hp; decide) x (by simp; omega) (by simp; omega)

/-- B.2 codes OOB (HTOOB = 1). -/
theorem tableB2_oob {cs : CodedTable} (h : assignCodes tableB2 = some cs) :
    (encode cs none).isSome :=
  encode_oob_isSome h (l := ⟨6, 0, 0, .oob⟩) (by decide) (by decide) rfl

/-- **Completeness of B.3**: the encoder codes every value in
`-257 − (2^32 − 1) … 75 + (2^32 − 1)`. -/
theorem tableB3_complete {cs : CodedTable} (h : assignCodes tableB3 = some cs) (x : Int)
    (h1 : -257 - (2 ^ 32 - 1) ≤ x) (h2 : x ≤ 75 + (2 ^ 32 - 1)) : (encode cs (some x)).isSome :=
  complete_of_shape h (lo := (-256)) (hi := 75) (by decide +kernel) (some 8) (some 7)
    (by intro p hp; cases hp; decide) (by intro p hp; cases hp; decide) x (by simp; omega) (by simp; omega)

/-- B.3 codes OOB (HTOOB = 1). -/
theorem tableB3_oob {cs : CodedTable} (h : assignCodes tableB3 = some cs) :
    (encode cs none).isSome :=
  encode_oob_isSome h (l := ⟨6, 0, 0, .oob⟩) (by decide) (by decide) rfl

/-- **Completeness of B.4**: the encoder codes every value in
`1 … 76 + (2^32 − 1)`. -/
theorem tableB4_complete {cs : CodedTable} (h : assignCodes tableB4 = some cs) (x : Int)
    (h1 : 1 ≤ x) (h2 : x ≤ 76 + (2 ^ 32 - 1)) : (encode cs (some x)).isSome :=
  complete_of_shape h (lo := 1) (hi := 76) (by decide +kernel) none (some 5)
    (by simp) (by intro p hp; cases hp; decide) x (by simp; omega) (by simp; omega)

/-- B.4 does not code OOB (HTOOB = 0). -/
theorem tableB4_noOob {cs : CodedTable} (h : assignCodes tableB4 = some cs) :
    encode cs none = none :=
  encode_none_of_noOob h (by decide)

/-- **Completeness of B.5**: the encoder codes every value in
`-256 − (2^32 − 1) … 76 + (2^32 − 1)`. -/
theorem tableB5_complete {cs : CodedTable} (h : assignCodes tableB5 = some cs) (x : Int)
    (h1 : -256 - (2 ^ 32 - 1) ≤ x) (h2 : x ≤ 76 + (2 ^ 32 - 1)) : (encode cs (some x)).isSome :=
  complete_of_shape h (lo := (-255)) (hi := 76) (by decide +kernel) (some 7) (some 6)
    (by intro p hp; cases hp; decide) (by intro p hp; cases hp; decide) x (by simp; omega) (by simp; omega)

/-- B.5 does not code OOB (HTOOB = 0). -/
theorem tableB5_noOob {cs : CodedTable} (h : assignCodes tableB5 = some cs) :
    encode cs none = none :=
  encode_none_of_noOob h (by decide)

/-- **Completeness of B.6**: the encoder codes every value in
`-2049 − (2^32 − 1) … 2048 + (2^32 − 1)`. -/
theorem tableB6_complete {cs : CodedTable} (h : assignCodes tableB6 = some cs) (x : Int)
    (h1 : -2049 - (2 ^ 32 - 1) ≤ x) (h2 : x ≤ 2048 + (2 ^ 32 - 1)) : (encode cs (some x)).isSome :=
  complete_of_shape h (lo := (-2048)) (hi := 2048) (by decide +kernel) (some 6) (some 6)
    (by intro p hp; cases hp; decide) (by intro p hp; cases hp; decide) x (by simp; omega) (by simp; omega)

/-- B.6 does not code OOB (HTOOB = 0). -/
theorem tableB6_noOob {cs : CodedTable} (h : assignCodes tableB6 = some cs) :
    encode cs none = none :=
  encode_none_of_noOob h (by decide)

/-- **Completeness of B.7**: the encoder codes every value in
`-1025 − (2^32 − 1) … 2048 + (2^32 − 1)`. -/
theorem tableB7_complete {cs : CodedTable} (h : assignCodes tableB7 = some cs) (x : Int)
    (h1 : -1025 - (2 ^ 32 - 1) ≤ x) (h2 : x ≤ 2048 + (2 ^ 32 - 1)) : (encode cs (some x)).isSome :=
  complete_of_shape h (lo := (-1024)) (hi := 2048) (by decide +kernel) (some 5) (some 5)
    (by intro p hp; cases hp; decide) (by intro p hp; cases hp; decide) x (by simp; omega) (by simp; omega)

/-- B.7 does not code OOB (HTOOB = 0). -/
theorem tableB7_noOob {cs : CodedTable} (h : assignCodes tableB7 = some cs) :
    encode cs none = none :=
  encode_none_of_noOob h (by decide)

/-- **Completeness of B.8**: the encoder codes every value in
`-16 − (2^32 − 1) … 1670 + (2^32 − 1)`. -/
theorem tableB8_complete {cs : CodedTable} (h : assignCodes tableB8 = some cs) (x : Int)
    (h1 : -16 - (2 ^ 32 - 1) ≤ x) (h2 : x ≤ 1670 + (2 ^ 32 - 1)) : (encode cs (some x)).isSome :=
  complete_of_shape h (lo := (-15)) (hi := 1670) (by decide +kernel) (some 9) (some 9)
    (by intro p hp; cases hp; decide) (by intro p hp; cases hp; decide) x (by simp; omega) (by simp; omega)

/-- B.8 codes OOB (HTOOB = 1). -/
theorem tableB8_oob {cs : CodedTable} (h : assignCodes tableB8 = some cs) :
    (encode cs none).isSome :=
  encode_oob_isSome h (l := ⟨2, 0, 0, .oob⟩) (by decide) (by decide) rfl

/-- **Completeness of B.9**: the encoder codes every value in
`-32 − (2^32 − 1) … 3339 + (2^32 − 1)`. -/
theorem tableB9_complete {cs : CodedTable} (h : assignCodes tableB9 = some cs) (x : Int)
    (h1 : -32 - (2 ^ 32 - 1) ≤ x) (h2 : x ≤ 3339 + (2 ^ 32 - 1)) : (encode cs (some x)).isSome :=
  complete_of_shape h (lo := (-31)) (hi := 3339) (by decide +kernel) (some 9) (some 9)
    (by intro p hp; cases hp; decide) (by intro p hp; cases hp; decide) x (by simp; omega) (by simp; omega)

/-- B.9 codes OOB (HTOOB = 1). -/
theorem tableB9_oob {cs : CodedTable} (h : assignCodes tableB9 = some cs) :
    (encode cs none).isSome :=
  encode_oob_isSome h (l := ⟨2, 0, 0, .oob⟩) (by decide) (by decide) rfl

/-- **Completeness of B.10**: the encoder codes every value in
`-22 − (2^32 − 1) … 4166 + (2^32 − 1)`. -/
theorem tableB10_complete {cs : CodedTable} (h : assignCodes tableB10 = some cs) (x : Int)
    (h1 : -22 - (2 ^ 32 - 1) ≤ x) (h2 : x ≤ 4166 + (2 ^ 32 - 1)) : (encode cs (some x)).isSome :=
  complete_of_shape h (lo := (-21)) (hi := 4166) (by decide +kernel) (some 8) (some 8)
    (by intro p hp; cases hp; decide) (by intro p hp; cases hp; decide) x (by simp; omega) (by simp; omega)

/-- B.10 codes OOB (HTOOB = 1). -/
theorem tableB10_oob {cs : CodedTable} (h : assignCodes tableB10 = some cs) :
    (encode cs none).isSome :=
  encode_oob_isSome h (l := ⟨2, 0, 0, .oob⟩) (by decide) (by decide) rfl

/-- **Completeness of B.11**: the encoder codes every value in
`1 … 141 + (2^32 − 1)`. -/
theorem tableB11_complete {cs : CodedTable} (h : assignCodes tableB11 = some cs) (x : Int)
    (h1 : 1 ≤ x) (h2 : x ≤ 141 + (2 ^ 32 - 1)) : (encode cs (some x)).isSome :=
  complete_of_shape h (lo := 1) (hi := 141) (by decide +kernel) none (some 7)
    (by simp) (by intro p hp; cases hp; decide) x (by simp; omega) (by simp; omega)

/-- B.11 does not code OOB (HTOOB = 0). -/
theorem tableB11_noOob {cs : CodedTable} (h : assignCodes tableB11 = some cs) :
    encode cs none = none :=
  encode_none_of_noOob h (by decide)

/-- **Completeness of B.12**: the encoder codes every value in
`1 … 73 + (2^32 − 1)`. -/
theorem tableB12_complete {cs : CodedTable} (h : assignCodes tableB12 = some cs) (x : Int)
    (h1 : 1 ≤ x) (h2 : x ≤ 73 + (2 ^ 32 - 1)) : (encode cs (some x)).isSome :=
  complete_of_shape h (lo := 1) (hi := 73) (by decide +kernel) none (some 8)
    (by simp) (by intro p hp; cases hp; decide) x (by simp; omega) (by simp; omega)

/-- B.12 does not code OOB (HTOOB = 0). -/
theorem tableB12_noOob {cs : CodedTable} (h : assignCodes tableB12 = some cs) :
    encode cs none = none :=
  encode_none_of_noOob h (by decide)

/-- **Completeness of B.13**: the encoder codes every value in
`1 … 141 + (2^32 − 1)`. -/
theorem tableB13_complete {cs : CodedTable} (h : assignCodes tableB13 = some cs) (x : Int)
    (h1 : 1 ≤ x) (h2 : x ≤ 141 + (2 ^ 32 - 1)) : (encode cs (some x)).isSome :=
  complete_of_shape h (lo := 1) (hi := 141) (by decide +kernel) none (some 7)
    (by simp) (by intro p hp; cases hp; decide) x (by simp; omega) (by simp; omega)

/-- B.13 does not code OOB (HTOOB = 0). -/
theorem tableB13_noOob {cs : CodedTable} (h : assignCodes tableB13 = some cs) :
    encode cs none = none :=
  encode_none_of_noOob h (by decide)

/-- **Completeness of B.14**: the encoder codes every value in
`-2 … 2`. -/
theorem tableB14_complete {cs : CodedTable} (h : assignCodes tableB14 = some cs) (x : Int)
    (h1 : -2 ≤ x) (h2 : x ≤ 2) : (encode cs (some x)).isSome :=
  complete_of_shape h (lo := (-2)) (hi := 3) (by decide +kernel) none none
    (by simp) (by simp) x (by simp; omega) (by simp; omega)

/-- B.14 does not code OOB (HTOOB = 0). -/
theorem tableB14_noOob {cs : CodedTable} (h : assignCodes tableB14 = some cs) :
    encode cs none = none :=
  encode_none_of_noOob h (by decide)

/-- **Completeness of B.15**: the encoder codes every value in
`-25 − (2^32 − 1) … 25 + (2^32 − 1)`. -/
theorem tableB15_complete {cs : CodedTable} (h : assignCodes tableB15 = some cs) (x : Int)
    (h1 : -25 - (2 ^ 32 - 1) ≤ x) (h2 : x ≤ 25 + (2 ^ 32 - 1)) : (encode cs (some x)).isSome :=
  complete_of_shape h (lo := (-24)) (hi := 25) (by decide +kernel) (some 7) (some 7)
    (by intro p hp; cases hp; decide) (by intro p hp; cases hp; decide) x (by simp; omega) (by simp; omega)

/-- B.15 does not code OOB (HTOOB = 0). -/
theorem tableB15_noOob {cs : CodedTable} (h : assignCodes tableB15 = some cs) :
    encode cs none = none :=
  encode_none_of_noOob h (by decide)

/-! ## Tests: the fast decoder on packed encodings -/

/-- Encode `v` with standard table `n`, pack with `tail`, decode with the fast table:
`true` when it returns `v` and leaves the padding and `tail`. -/
def fastRoundTrips (n : Nat) (v : Option Int) (tail : List UInt8) : Bool :=
  match standardTables[n - 1]?, JBIG2.Huffman.standardFast n with
  | some t, some ft =>
    match assignCodes t with
    | some cs =>
      match encode cs v with
      | some bits =>
        match ft.decode (JBIG2.BitReader.ofByteArray (pack (encodeBytes bits ++ tail))) with
        | .ok (w, b') => w == v &&
            b'.remBits == List.replicate ((8 - bits.length % 8) % 8) false ++ bitsOfList tail
        | .error _ => false
      | none => false
    | none => false
  | _, _ => false

#guard fastRoundTrips 1 (some 65808) [0xAB]
#guard fastRoundTrips 2 none [0x01, 0x02]
#guard fastRoundTrips 3 (some (-257 - (2 ^ 32 - 1))) []
#guard fastRoundTrips 6 (some 2047) [0xFF]
#guard fastRoundTrips 8 (some 1670) []
#guard fastRoundTrips 10 none [0x00]
#guard fastRoundTrips 14 (some (-2)) [0x55]
#guard fastRoundTrips 15 (some (25 + (2 ^ 32 - 1))) []
#guard (List.range 15).all fun i => fastRoundTrips (i + 1) (some 5) [0xC3] ||
  (i + 1 == 14 && !fastRoundTrips (i + 1) (some 5) [0xC3])

end JBIG2.Spec.HuffmanRoundTrip
