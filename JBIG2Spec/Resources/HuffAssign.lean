import JBIG2Spec.HuffmanEquiv

/-!
# Huffman code assignment resources (Plan §4 S3, T.88 B.2 and B.3)

Work counts list elements scanned by the two initial maps, maximum fold,
length counts, assignment passes and final conversion, plus one dispatch per
length and one visit per emitted bit. A valid line is charged its full bit
length even when a later line fails. These counts also bound cumulative
list-cell requests, with input lines shared. Numeric code temporaries are
bounded separately, including oversubscribed input before the final test.
-/

namespace JBIG2.Resources

open Spec.Huffman
open Spec.HuffmanEquiv

/-- Bounds for an input table, separately usable for user and symbol tables. -/
def HuffFields (t : Table) (p r : Nat) : Prop :=
  ∀ l ∈ t, l.prefLen ≤ p ∧ l.rangeLen ≤ r

/-- An input prefix ceiling bounds the actual fuel computed by B.3. -/
theorem huff_fuel {t : Table} {p : Nat} (fields : ∀ l ∈ t, l.prefLen ≤ p) :
    lenMax (t.map Line.prefLen) ≤ p := by
  suffices ∀ a ≤ p, (t.map Line.prefLen).foldl max a ≤ p from this 0 (Nat.zero_le _)
  induction t with
  | nil => exact fun _ h => h
  | cons l ls ih =>
    intro a ha
    simp only [List.map_cons, List.foldl_cons]
    exact ih (fun x hx => fields x (List.mem_cons_of_mem _ hx)) _
      (Nat.max_le.mpr ⟨ha, fields l (by simp)⟩)

/-- A numeric table has one entry per line. A zero prefix can leave the
numeric code absent. -/
abbrev NumericTable := List (Line × Option Nat)

/-- Count each iteration of the line loop, returning its actual table. -/
def meteredAt (k : Nat) : Nat → NumericTable → Nat × NumericTable
  | _, [] => (0, [])
  | c, (l, o) :: rest =>
    if l.prefLen = k then
      let z := meteredAt k (c+1) rest
      (z.1 + 1, (l, some c) :: z.2)
    else
      let z := meteredAt k c rest
      (z.1 + 1, (l, o) :: z.2)

/-- Erasing the meter gives the production line loop. Its temporary list
has the same length and line order as the input. -/
theorem meteredAt_eq (k c : Nat) (z : NumericTable) :
    meteredAt k c z = (z.length, assignAtLen k c z) ∧
    (assignAtLen k c z).map Prod.fst = z.map Prod.fst := by
  induction z generalizing c with
  | nil => exact ⟨rfl, rfl⟩
  | cons a z ih =>
    obtain ⟨l,o⟩ := a
    by_cases h : l.prefLen = k <;>
      simp [meteredAt, assignAtLen, h, (ih _).1, (ih _).2]

/-- Maximum numeric field, using zero for unassigned entries. -/
def NumericBound (z : NumericTable) (bound : Nat) : Prop :=
  ∀ e ∈ z, e.2.getD 0 ≤ bound

/-- All increments in a pass fit the start code plus the number of lines. -/
theorem assignAt_bound (k c : Nat) (z : NumericTable) (B : Nat)
    (prev : NumericBound z B) (cap : c + z.length ≤ B) :
    NumericBound (assignAtLen k c z) B := by
  induction z generalizing c with
  | nil => exact prev
  | cons a z ih =>
    obtain ⟨l,o⟩ := a
    have tail : NumericBound z B := fun e h => prev e (List.mem_cons_of_mem _ h)
    simp only [List.length_cons] at cap
    rw [assignAtLen]
    split
    · intro e he
      rcases List.mem_cons.mp he with rfl | h
      · change c ≤ B; omega
      · exact ih _ tail (by omega) _ h
    · intro e he
      rcases List.mem_cons.mp he with rfl | h
      · exact prev _ (by simp)
      · exact ih _ tail (by omega) _ h

/-- Count length passes and scans. The peak records an upper bound on
FIRSTCODE and CURCODE, including the increment after the final assignment. -/
structure PrefixMeter where
  /-- Number of charged dispatches and list visits. -/
  ticks : Nat
  /-- Largest starting code plus its possible increments. -/
  peak : Nat
  /-- The table at loop exit. -/
  table : NumericTable

/-- Instrument B.3 step 3. LENCOUNT[0] is constant and scans no list. -/
def meteredLoop (ps : List Nat) : Nat → Nat → Nat → NumericTable → PrefixMeter
  | 0, _, prev, z => ⟨0, prev, z⟩
  | fuel + 1, k, prev, z =>
    let first := (prev + lenCount ps (k-1)) * 2
    let pass := meteredAt k first z
    let tail := meteredLoop ps fuel (k+1) first pass.2
    let scan := if k-1 = 0 then 0 else ps.length
    ⟨1 + scan + pass.1 + tail.ticks, max (first + pass.1) tail.peak, tail.table⟩

/-- Erasure, order and all pass bounds. The bound on intermediate numeric
codes uses no Kraft inequality, so it applies when B.3 will reject a line. -/
theorem meteredLoop_bounds (ps : List Nat) (fuel k prev : Nat) (z : NumericTable)
    (hlen : z.length = ps.length) :
    let m := meteredLoop ps fuel k prev z
    m.table = assignLoop ps fuel k prev z ∧ m.table.map Prod.fst = z.map Prod.fst ∧
    m.ticks ≤ (1 + 2 * ps.length) * fuel ∧
    m.peak ≤ (prev + 2 * ps.length) * 2 ^ fuel ∧
    ∀ B, NumericBound z B → m.peak ≤ B → NumericBound m.table B := by
  induction fuel generalizing k prev z with
  | zero =>
    simp only [meteredLoop, assignLoop, Nat.mul_zero, Nat.pow_zero, Nat.mul_one]
    exact ⟨True.intro, True.intro, Nat.le_refl _, by omega, fun _ h _ => h⟩
  | succ fuel ih =>
    let first := (prev + lenCount ps (k-1)) * 2
    have pass := meteredAt_eq k first z
    have same : (assignAtLen k first z).length = ps.length := by
      simpa [hlen] using congrArg List.length pass.2
    obtain ⟨er, order, cost, peak, nums⟩ := ih (k+1) first _ same
    have count : lenCount ps (k-1) ≤ ps.length := by
      unfold lenCount
      split
      · exact Nat.zero_le _
      · exact List.count_le_length
    have next : first + 2 * ps.length ≤ (prev + 2 * ps.length) * 2 := by
      unfold first; omega
    have big := Nat.mul_le_mul_right (2 ^ fuel) next
    rw [Nat.mul_assoc, ← Nat.pow_succ'] at big
    have small : first + 2 * ps.length ≤ (first + 2 * ps.length) * 2 ^ fuel :=
      Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
    dsimp only
    rw [meteredLoop, assignLoop]
    dsimp only
    unfold first at pass er order cost peak nums
    rw [pass.1]
    dsimp only
    refine ⟨er, order.trans pass.2, ?_, Nat.max_le.mpr ⟨?_, Nat.le_trans peak big⟩, ?_⟩
    · rw [Nat.mul_succ (1 + 2 * ps.length) fuel]
      split <;> omega
    · exact Nat.le_trans (by omega : first + z.length ≤ first + 2 * ps.length)
        (Nat.le_trans small big)
    · intro B hz cap
      have h := Nat.max_le.mp cap
      exact nums B (assignAt_bound _ _ _ B hz h.1) h.2

/-- Charge the actual output list of each assignment pass, including the
last pass and any intermediate lists subsequently discarded. -/
def passCells (ps : List Nat) : Nat → Nat → Nat → NumericTable → Nat
  | 0, _, _, _ => 0
  | fuel + 1, k, prev, z =>
    let first := (prev + lenCount ps (k-1)) * 2
    let next := assignAtLen k first z
    next.length + passCells ps fuel (k+1) first next

/-- Every pass rebuilds exactly one entry per line. -/
theorem passCells_eq (ps : List Nat) (fuel k prev : Nat) (z : NumericTable) :
    passCells ps fuel k prev z = z.length * fuel := by
  induction fuel generalizing k prev z with
  | zero => simp [passCells]
  | succ fuel ih =>
    let first := (prev + lenCount ps (k-1)) * 2
    have len := congrArg List.length (meteredAt_eq k first z).2
    simp only [List.length_map] at len
    rw [passCells]
    rw [ih, len, Nat.mul_succ, Nat.add_comm]

/-- Meter the two maps and LENMAX fold in addition to the length passes. -/
def meteredPrefix (t : Table) : PrefixMeter :=
  let ps := t.map Line.prefLen
  let z := t.map fun l => (l, none)
  let m := meteredLoop ps (lenMax ps) 1 0 z
  { m with ticks := t.length + ps.length + t.length + m.ticks }

/-- Maximum work of the numeric phase for N lines and prefix ceiling P. -/
def prefixBudget (N P : Nat) : Nat := 3 * N + (1 + 2 * N) * P

/-- All numeric temporaries, line order and work are bounded before checking
any code for oversubscription. -/
theorem meteredPrefix_bounds {t : Table} {N P : Nat} (size : t.length ≤ N)
    (fields : ∀ l ∈ t, l.prefLen ≤ P) :
    let m := meteredPrefix t
    m.table = assignPrefixCodes t ∧ m.table.map Prod.fst = t ∧
    m.table.length = t.length ∧ m.ticks ≤ prefixBudget N P ∧
    m.peak ≤ 2 * N * 2 ^ P ∧ NumericBound m.table (2 * N * 2 ^ P) := by
  let ps := t.map Line.prefLen
  let z : NumericTable := t.map fun l => (l, none)
  have hp : ps.length = t.length := List.length_map _
  have hz : z.length = t.length := List.length_map _
  have hn : ps.length ≤ N := hp ▸ size
  have hf : lenMax ps ≤ P := huff_fuel fields
  obtain ⟨er, order, cost, peak, nums⟩ := meteredLoop_bounds ps (lenMax ps) 1 0 z (hz.trans hp.symm)
  have ht : z.map Prod.fst = t := by simp [z, Function.comp_def]
  have len := congrArg List.length (order.trans ht)
  rw [List.length_map] at len
  have big := Nat.le_trans peak
    (Nat.mul_le_mul (show 0 + 2 * ps.length ≤ 2 * N by omega)
      (Nat.pow_le_pow_right (by decide : 0 < 2) hf))
  have work := Nat.le_trans cost
    (Nat.mul_le_mul (show 1 + 2 * ps.length ≤ 1 + 2 * N by omega) hf)
  refine ⟨er, order.trans ht, len, Nat.add_le_add ?_ work, big, nums _ ?_ big⟩
  · change t.length + ps.length + t.length ≤ 3 * N
    omega
  · intro e he
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp he
    exact Nat.zero_le _

/-- The conversion loop charges each entry up to and including the first
rejection. Valid numeric entries pay for the bits of their codes. -/
def meteredFinish : NumericTable → Nat × Option CodedTable
  | [] => (0, some [])
  | (_, none) :: z =>
    let m := meteredFinish z
    (1 + m.1, m.2)
  | (l, some c) :: z =>
    if l.prefLen ≤ maxPrefLen ∧ c < 2 ^ l.prefLen then
      let m := meteredFinish z
      let bits := codeBits l.prefLen c
      (1 + bits.length + m.1, m.2.map ((l, bits) :: ·))
    else (1, none)

/-- The conversion meter erases to `finish` on failure too. No output list
gains entries when zero-length lines are discarded. -/
theorem meteredFinish_bounds (z : NumericTable) {P : Nat}
    (fields : ∀ l ∈ z.map Prod.fst, l.prefLen ≤ P) :
    let m := meteredFinish z
    m.2 = finish z ∧ m.1 ≤ (1 + P) * z.length ∧
    ∀ cs, m.2 = some cs → cs.length ≤ z.length := by
  induction z with
  | nil => simp [meteredFinish, finish]
  | cons a z ih =>
    obtain ⟨l, o⟩ := a
    have hl := fields l (by simp)
    obtain ⟨er, work, len⟩ := ih (fun a ha => fields a (List.mem_cons_of_mem _ ha))
    rw [List.length_cons, Nat.mul_succ]
    cases o with
    | none =>
      refine ⟨er, ?_, ?_⟩
      · change 1 + (meteredFinish z).1 ≤ _
        omega
      · exact fun cs h => Nat.le_succ_of_le (len cs h)
    | some c =>
      dsimp only
      rw [meteredFinish, finish]
      split
      · refine ⟨by simp only [er], ?_, ?_⟩
        · dsimp only
          rw [length_codeBits]
          omega
        · intro cs ok
          obtain ⟨ys, h, rfl⟩ := Option.map_eq_some_iff.mp ok
          exact Nat.succ_le_succ (len ys h)
      · simp; omega

/-- Metered version of `assignCodes`, retaining the rejection result. -/
def meteredAssign (t : Table) : Nat × Option CodedTable :=
  let prefixPass := meteredPrefix t
  let bits := meteredFinish prefixPass.table
  (prefixPass.ticks + bits.1, bits.2)

/-- Cumulative assignment work and list-cell budget including final conversion. -/
def assignmentBudget (N P : Nat) : Nat := prefixBudget N P + (1 + P) * N

/-- B.3 for arbitrary tables, including invalid ones. The caller supplies a
ceiling on input fields because the numeric loop runs before rejection. -/
theorem meteredAssign_bounds {t : Table} {N P : Nat} (size : t.length ≤ N)
    (fields : ∀ l ∈ t, l.prefLen ≤ P) :
    (meteredAssign t).2 = assignCodes t ∧
    (meteredAssign t).1 ≤ assignmentBudget N P ∧
    ∀ cs, assignCodes t = some cs → cs.length ≤ t.length := by
  obtain ⟨er, order, len, work, _⟩ := meteredPrefix_bounds size fields
  obtain ⟨ef, cost, out⟩ := meteredFinish_bounds (meteredPrefix t).table
    (P := P) (by rw [order]; exact fields)
  rw [len] at cost out
  have eq : (meteredFinish (meteredPrefix t).table).2 = assignCodes t := by
    rw [ef, er, assignCodes]
  exact ⟨eq, Nat.add_le_add work (Nat.le_trans cost (Nat.mul_le_mul_left _ size)),
    fun cs h => out cs (eq.trans h)⟩

/-- List-cell bound covering the initial maps, all temporary numeric tables,
and final list/bit charges. It holds even when the final result is absent. -/
theorem assignment_cells {t : Table} {N P : Nat} (size : t.length ≤ N)
    (fields : ∀ l ∈ t, l.prefLen ≤ P) :
    let ps := t.map Line.prefLen
    let z : NumericTable := t.map fun l => (l, none)
    ps.length + z.length + passCells ps (lenMax ps) 1 0 z +
        (meteredFinish (assignPrefixCodes t)).1 ≤
      2 * N + N * P + (1 + P) * N := by
  obtain ⟨er, order, len, _⟩ := meteredPrefix_bounds size fields
  rw [er] at order len
  have conv := (meteredFinish_bounds (assignPrefixCodes t)
    (P := P) (by rw [order]; exact fields)).2.1
  rw [len] at conv
  dsimp only
  rw [passCells_eq, List.length_map, List.length_map]
  exact Nat.add_le_add (Nat.add_le_add (by omega) (Nat.mul_le_mul size (huff_fuel fields)))
    (Nat.le_trans conv (Nat.mul_le_mul_left _ size))

/-- The maximum used as loop fuel is a ceiling even for untrusted input
supplied directly as lines, with no assumption about the parser. -/
theorem huff_self_ceiling (t : Table) : ∀ l ∈ t, l.prefLen ≤ lenMax (t.map Line.prefLen) := by
  intro l hl
  have h : l.prefLen ∈ t.map Line.prefLen := List.mem_map_of_mem hl
  unfold lenMax
  rw [List.foldl_max_eq_max (List.ne_nil_of_mem h)]
  exact Nat.le_trans (List.le_max_of_mem h) (Nat.le_max_right ..)

/-- Unconditional erasure and work bound. Arbitrary tables can have a fuel
larger than 255 even though such codes will be rejected by `finish`. -/
theorem meteredAssign_eq (t : Table) :
    (meteredAssign t).2 = assignCodes t ∧
    (meteredAssign t).1 ≤ assignmentBudget t.length (lenMax (t.map Line.prefLen)) := by
  obtain ⟨er, work, _⟩ := meteredAssign_bounds (Nat.le_refl _) (huff_self_ceiling t)
  exact ⟨er, work⟩

/-- Total number of bits stored in the lists of a coded table. -/
def codeStorage (cs : CodedTable) : Nat := (cs.map (fun e => e.2.length)).sum

/-- Every successful assignment retains only original lines, with the
corresponding length and the independent B.3 ceiling. -/
theorem assigned_line {t : Table} {cs : CodedTable} (ok : assignCodes t = some cs)
    {e : Line × List Bool} (he : e ∈ cs) :
    e.1 ∈ t ∧ e.2.length = e.1.prefLen ∧ 1 ≤ e.2.length ∧ e.2.length ≤ maxPrefLen := by
  have hc := (assignCodes_wellCoded ok).2 e he
  have hl := finish_len _ cs e ok he
  obtain ⟨a, ha, _, _, _, eq⟩ := mem_finish _ cs e ok he
  obtain ⟨er, order, _⟩ := meteredPrefix_bounds (Nat.le_refl _) (huff_self_ceiling t)
  rw [er] at order
  refine ⟨?_, hl.1, hc⟩
  rw [eq, ← order]
  exact List.mem_map_of_mem ha

private theorem codeStorage_le (cs : CodedTable) (P : Nat)
    (fields : ∀ e ∈ cs, e.2.length ≤ P) : codeStorage cs ≤ P * cs.length := by
  induction cs with
  | nil => simp [codeStorage]
  | cons e cs ih =>
    have tail := ih (fun x hx => fields x (List.mem_cons_of_mem _ hx))
    have head := fields e (by simp)
    change e.2.length + codeStorage cs ≤ P * (cs.length + 1)
    rw [Nat.mul_succ]
    omega

/-- The bounds needed by lookup-table construction and value decoding.
N counts lines, P bounds prefix bits and R bounds value-offset bits. -/
theorem HuffFields.coded {t : Table} {P R N : Nat} {cs : CodedTable}
    (fields : HuffFields t P R) (size : t.length ≤ N) (ok : assignCodes t = some cs) :
    cs.length ≤ N ∧ codeStorage cs ≤ P * N ∧
    ∀ e ∈ cs, e.2.length ≤ P ∧ e.1.rangeLen ≤ R := by
  have len := Nat.le_trans ((meteredAssign_bounds size
    (P := P) (fun l h => (fields l h).1)).2.2 cs ok) size
  have each : ∀ e ∈ cs, e.2.length ≤ P ∧ e.1.rangeLen ≤ R := by
    intro e he
    obtain ⟨mem, bits, _⟩ := assigned_line ok he
    rw [bits]
    exact fields _ mem
  exact ⟨len, Nat.le_trans (codeStorage_le cs P (fun e h => (each e h).1))
    (Nat.mul_le_mul_left _ len), each⟩

private theorem byte_field {x n : Nat} (hx : x < 2 ^ n) (hn : n ≤ 8) : x ≤ 255 := by
  have : x < 2 ^ 8 := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hn)
  omega

private theorem normal_fields {ps rs : Nat} {high cur : Int} {ls : List Line}
    (chain : NormalChain ps rs high cur ls) (hp : ps ≤ 8) (hr : rs ≤ 8) :
    HuffFields ls 255 255 := by
  induction ls generalizing cur with
  | nil => simp [HuffFields]
  | cons l ls ih =>
    obtain ⟨_, _, _, p, r, tail⟩ := chain
    intro e he
    rcases List.mem_cons.mp he with rfl | h
    · exact ⟨byte_field p hp, byte_field r hr⟩
    · exact ih tail _ h

/-- Source of the user-table ceiling. HTPS and HTRS occupy three bits
each plus one. Lower and upper range lengths are fixed at 32. These
bounds already hold before B.3 and thus also on assignment failure. -/
theorem user_fields {L : Limits} {hd : CodeTableHeader} {b b' : BitReader} {t : Table}
    (wf : hd.WF) (ok : Huffman.parseUserLines L hd b = .ok (t,b')) :
    t.length ≤ L.maxHuffmanLines ∧ HuffFields t maxPrefLen 255 := by
  obtain ⟨normals, pl, pu, po, rfl, chain, hl, hu, ho, _, _, len⟩ := parseUserLines_spec ok
  have hp := wf.2.1
  have normal := normal_fields chain hp wf.2.2.2.1
  refine ⟨len, ?_⟩
  intro l h
  simp only [Huffman.userTable, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with (h | rfl | rfl) | h
  · exact normal _ h
  · exact ⟨byte_field hl hp, by change 32 ≤ 255; decide⟩
  · exact ⟨byte_field hu hp, by change 32 ≤ 255; decide⟩
  · split at h
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨byte_field ho hp, Nat.zero_le _⟩
    · contradiction

/-- At the actual call site the parsed header and lines suffice to bound
assignment without assuming acceptance. The rejecting branch returns the
exact diagnostic and never invokes the fast-table builder. -/
theorem user_assignment {L : Limits} {r r' : Reader} {hd : CodeTableHeader}
    {b : BitReader} {t : Table} (header : parseCodeTableHeader r = .ok (hd, r'))
    (lines : Huffman.parseUserLines L hd (BitReader.ofReader r' .huffman) = .ok (t,b)) :
    (meteredAssign t).2 = assignCodes t ∧
    (meteredAssign t).1 ≤ assignmentBudget L.maxHuffmanLines maxPrefLen ∧
    match assignCodes t with
    | none => Huffman.parseCodeTable L r = .error (Error.malformed .huffman r'.pos 53 7)
    | some cs =>
      Huffman.parseCodeTable L r = .ok (t, Huffman.FastTable.ofCoded cs, b.toReader r.stage) ∧
      cs.length ≤ L.maxHuffmanLines ∧ codeStorage cs ≤ maxPrefLen * L.maxHuffmanLines ∧
      ∀ e ∈ cs, e.2.length ≤ maxPrefLen ∧ e.1.rangeLen ≤ 255 := by
  obtain ⟨size, fields⟩ := user_fields (parseCodeTableHeader_spec header).2 lines
  obtain ⟨er, cost, _⟩ := meteredAssign_bounds size
    (P := maxPrefLen) (fun l h => (fields l h).1)
  refine ⟨er, cost, ?_⟩
  simp only [Huffman.parseCodeTable, header, lines]
  cases ha : assignCodes t with
  | none => rfl
  | some cs => exact ⟨rfl, fields.coded size ha⟩

end JBIG2.Resources
