import JBIG2Spec.Resources.MQ
import JBIG2Spec.Resources.Huffman

/-!
# Resource bounds for symbol ID tables (Plan §4 S3, T.88 7.4.3.1.7 and Table 17)

Count logical length cells (including reversals and run replication), array
insertions, guard and run dispatch, bit attempts and B.3/B.4 work. Bounds
include rejected tables and partial run streams. Array cells count logical
writes, independent of runtime capacity and ownership.
-/

namespace JBIG2.Resources

open Spec.Huffman Huffman TextSegment

/-- Zip indices and build lines, then charge assignment and lookup construction. -/
def meteredIndex (ls : List Nat) (which off : Nat) : Nat × Except Error FastTable :=
  let m := meteredTable (indexLines ls)
  (2 * ls.length + m.1, match m.2 with
    | none => .error (Error.malformed .text off which 21)
    | some ft => .ok ft)

/-- Two line-building passes, assignment, and at most one lookup table. -/
def indexBudget (N P : Nat) := 2 * N + assignmentBudget N P + fastBudget N P

/-- The list of lines and both fields are bounded before assignment. -/
theorem index_fields {ls : List Nat} {P : Nat} (h : ∀ x ∈ ls, x ≤ P) :
    (indexLines ls).length = ls.length ∧ HuffFields (indexLines ls) P 0 := by
  refine ⟨by simp [indexLines], ?_⟩
  intro e he
  obtain ⟨⟨x,i⟩,hx,rfl⟩ := List.mem_map.mp he
  exact ⟨h x (List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp hx)), Nat.le_refl _⟩

/-- Assignment errors preserve the table selector and offset. -/
theorem meteredIndex_eq {ls : List Nat} {N P : Nat} (size : ls.length ≤ N)
    (fields : ∀ x ∈ ls, x ≤ P) (which off : Nat) :
    (meteredIndex ls which off).2 = indexTable ls which off ∧
    (meteredIndex ls which off).1 ≤ indexBudget N P ∧
    ∀ ft, indexTable ls which off = .ok ft → FastBound ft N P 0 := by
  obtain ⟨len,f⟩ := index_fields fields
  obtain ⟨e,w,_⟩ := meteredTable_eq f (len ▸ size : (indexLines ls).length ≤ N)
  simp only [meteredIndex, indexTable, assignIndexCodes_eq, e, FastTable.ofTable, indexBudget]
  refine ⟨?_, by omega, ?_⟩
  · cases assignCodes (indexLines ls) <;> rfl
  intro ft ok
  split at ok
  · rename_i cs hc
    cases ok
    exact f.fast (by omega) hc
  · cases ok

/-- Four bits per run code. Cons only on success and reverse once at the end. -/
def meteredRunLengths : Nat → List Nat → BitReader → LineMeter (List Nat × BitReader)
  | 0, acc, b => ⟨1+acc.length, acc.length, .ok (acc.reverse,b)⟩
  | k+1, acc, b =>
    let r := meteredRead b 0 4
    match r.2 with
    | .error e => ⟨1+r.1,0,.error e⟩
    | .ok (v,s) =>
      let m := meteredRunLengths k (v::acc) s
      ⟨2+r.1+m.work,1+m.cells,m.out⟩

/-- At k = 35 and empty accumulator at most 70 length-list cells are requested. -/
theorem meteredRunLengths_eq (k : Nat) (acc : List Nat) (b : BitReader)
    (fields : ∀ x ∈ acc, x ≤ 15) :
    let m := meteredRunLengths k acc b
    m.out = readRunLengths k acc b ∧ m.work ≤ 7*k + acc.length + 1 ∧
    m.cells ≤ 2*k + acc.length ∧
    ∀ ls s, readRunLengths k acc b = .ok (ls,s) →
      ls.length = acc.length + k ∧ ∀ x ∈ ls, x ≤ 15 := by
  dsimp only
  induction k generalizing acc b with
  | zero =>
    rw [meteredRunLengths, readRunLengths]
    refine ⟨rfl, by dsimp only; omega, by dsimp only; omega, ?_⟩
    intro ls s ok
    cases ok
    simpa using fields
  | succ k ih =>
    obtain ⟨e,c⟩ := meteredRead_eq b 4
    rw [meteredRunLengths, readRunLengths]
    simp only [e]
    cases hr : b.readBits 4 with
    | error err => exact ⟨rfl, by dsimp only; omega, Nat.zero_le _, by intro _ _ h; cases h⟩
    | ok a =>
      obtain ⟨v,s⟩ := a
      have hv := (Spec.HuffmanEquiv.readBits_spec hr).2.2.1
      obtain ⟨eq,w,cells,h⟩ := ih (v::acc) s (by intro x hx; rcases List.mem_cons.mp hx with rfl|h; omega; exact fields _ h)
      simp only [List.length_cons] at w cells h
      refine ⟨eq, by dsimp only; omega, by dsimp only; omega, ?_⟩
      intro ls t ok
      obtain ⟨len,f⟩ := h ls t ok
      exact ⟨by omega,f⟩

/-- RUNCODE32 uses the previous length. RUNCODE33 and RUNCODE34 use zero. -/
def repeatedLen (c : Nat) (a : Array Nat) (off : Nat) : Except Error Nat :=
  if c == 32 then
    match a.back? with
    | some l => .ok l
    | none => .error (Error.malformed .text off 0 22)
  else .ok 0

/-- Extra-bit widths and run bases from Table 32. -/
def runExtra (c : Nat) : Nat × Nat :=
  if c == 32 then (2,3) else if c == 33 then (3,3) else (7,11)

/-- One expansion, charging the replicate and the append only if the
actual pushRun guard succeeds. -/
def meteredExpansion (n c : Nat) (a : Array Nat) (b : BitReader) (off : Nat) :
    LineMeter (Array Nat × BitReader) :=
  let p := runExtra c
  let r := meteredRead b 0 p.1
  match r.2 with
  | .error e => ⟨1+r.1,0,.error e⟩
  | .ok (extra,s) =>
    match repeatedLen c a off with
    | .error e => ⟨2+r.1,0,.error e⟩
    | .ok l =>
      let count := extra+p.2
      match pushRun n a l count off with
      | .error e => ⟨3+r.1,0,.error e⟩
      | .ok xs => ⟨3+r.1+2*count,2*count,.ok (xs,s)⟩

/-- A step either fails before appending, or grows the array within n
and charges at most two cells per newly inserted length. -/
def RunStepBound (n : Nat) (a : Array Nat) (m : LineMeter (Array Nat × BitReader)) : Prop :=
  match m.out with
  | .error _ => m.cells = 0
  | .ok (xs,_) =>
    a.size < xs.size ∧ xs.size ≤ n ∧ m.cells ≤ 2*(xs.size-a.size) ∧
      ∀ x ∈ xs, x ≤ 31

/-- Table 32 has 2, 3 or 7 extra bits. Repeat without a predecessor
and excessive runs fail before allocating any length cells. -/
theorem meteredExpansion_bound (n c : Nat) (a : Array Nat) (b : BitReader) (off : Nat)
    (fields : ∀ x ∈ a, x ≤ 31) :
    let m := meteredExpansion n c a b off
    m.work ≤ 10 + m.cells ∧ RunStepBound n a m := by
  have p : (runExtra c).1 ≤ 7 ∧ 0 < (runExtra c).2 := by
    unfold runExtra
    split
    · decide
    split <;> decide
  obtain ⟨e,w⟩ := meteredRead_eq b (runExtra c).1
  simp only [meteredExpansion,e,RunStepBound]
  cases b.readBits (runExtra c).1 with
  | error err => exact ⟨by dsimp only; omega,rfl⟩
  | ok pair =>
    obtain ⟨extra,s⟩ := pair
    dsimp only
    cases hl : repeatedLen c a off with
    | error err => exact ⟨by dsimp only; omega,rfl⟩
    | ok l =>
      have len : l ≤ 31 := by
        unfold repeatedLen at hl
        split at hl
        · cases h : a.back? with
          | none => simp [h] at hl
          | some y =>
            rw [h] at hl
            cases hl
            rw [Array.back?_eq_getElem?] at h
            exact fields _ (Array.mem_of_getElem? h)
        · cases hl; decide
      by_cases fits : a.size + (extra + (runExtra c).2) ≤ n
      · simp only [pushRun, fits, ↓reduceIte, Array.size_append, Array.size_replicate]
        refine ⟨by omega, by omega, trivial, by omega, ?_⟩
        intro x hx
        rcases Array.mem_append.mp hx with h|h
        · exact fields x h
        · exact (Array.mem_replicate.mp h).2 ▸ len
      · simp only [pushRun, fits, ↓reduceIte]; exact ⟨by omega,trivial⟩

/-- One decoded run, including direct lengths and the OOB rejection. -/
def meteredRunStep (rt : FastTable) (n : Nat) (a : Array Nat) (b : BitReader) :
    LineMeter (Array Nat × BitReader) :=
  let d := meteredNoOOB rt b
  match d.2 with
  | .error e => ⟨d.1,0,.error e⟩
  | .ok (v,s) =>
    if v.toNat < 32 then ⟨d.1+2,1,.ok (a.push v.toNat,s)⟩
    else
      let r := meteredExpansion n v.toNat a s (b.bpos/8)
      ⟨d.1+1+r.work,r.cells,r.out⟩

/-- Allow a loop guard, a run lookup, dispatch and up to seven extra bits. -/
def runBudget := huffReadBudget 35 0 + 13

/-- A successful step advances by at least one length, so n steps suffice. -/
theorem meteredRunStep_bound {rt : FastTable} (inv : FastBound rt 35 15 0)
    {n : Nat} {a : Array Nat} (small : a.size < n) (b : BitReader)
    (fields : ∀ x ∈ a, x ≤ 31) :
    let m := meteredRunStep rt n a b
    1 + m.work ≤ runBudget + m.cells ∧ RunStepBound n a m := by
  obtain ⟨eq,w⟩ := inv.decodeNoOOB b
  simp only [meteredRunStep, eq, runBudget]
  cases rt.decodeNoOOB b with
  | error e => exact ⟨by dsimp only; omega, rfl⟩
  | ok pair =>
    obtain ⟨v,s⟩ := pair
    dsimp only
    split
    · simp only [RunStepBound,Array.size_push]
      refine ⟨by omega,by omega,by omega,by omega,?_⟩
      intro x hx
      rcases Array.mem_push.mp hx with h|h
      · exact fields x h
      · omega
    · obtain ⟨w',ok⟩ := meteredExpansion_bound n v.toNat a s (b.bpos/8) fields
      exact ⟨by dsimp only; omega,ok⟩

/-- Meter the exact chain of successful expansions until n is reached
or the first error is returned. -/
def meteredSymLengths (rt : FastTable) (n : Nat) :
    Nat → Array Nat → BitReader → LineMeter (Array Nat × BitReader)
  | 0,a,b =>
    if a.size < n then ⟨1,0,.error (Error.malformed .text (b.bpos/8) a.size 24)⟩
    else ⟨1,0,.ok (a,b)⟩
  | k+1,a,b =>
    if n ≤ a.size then ⟨1,0,.ok (a,b)⟩
    else
      let m := meteredRunStep rt n a b
      match m.out with
      | .error e => ⟨1+m.work,m.cells,.error e⟩
      | .ok (xs,s) =>
        let z := meteredSymLengths rt n k xs s
        ⟨1+m.work+z.work,m.cells+z.cells,z.out⟩

/-- Erasure of the run loop, including the defensive fuel branch. -/
theorem meteredSymLengths_eq {rt : FastTable} (inv : FastBound rt 35 15 0)
    (n k : Nat) (a : Array Nat) (b : BitReader) :
    (meteredSymLengths rt n k a b).out = readSymLengths rt n k a b := by
  induction k generalizing a b with
  | zero =>
    rw [meteredSymLengths,readSymLengths]
    split <;> rfl
  | succ k ih =>
    rw [meteredSymLengths,readSymLengths]
    split
    · rfl
    simp only [meteredRunStep,(inv.decodeNoOOB b).1]
    cases rt.decodeNoOOB b with
    | error e => rfl
    | ok pair =>
      obtain ⟨v,s⟩ := pair
      dsimp only
      by_cases short : v.toNat < 32
      · simp only [short, ↓reduceIte, ih]
      · have eq := (meteredRead_eq s (runExtra v.toNat).1).1
        simp only [short, ↓reduceIte, meteredExpansion,eq]
        generalize h : runExtra v.toNat = p
        unfold runExtra at h
        rw [h]
        obtain ⟨bits,base⟩ := p
        dsimp only
        cases s.readBits bits with
        | error e => rfl
        | ok pair =>
          obtain ⟨extra,t⟩ := pair
          dsimp only
          change _ = match repeatedLen v.toNat a (b.bpos/8) with
            | .error e => Except.error e
            | .ok l => match pushRun n a l (extra+base) (b.bpos/8) with
              | .ok xs => readSymLengths rt n k xs t
              | .error e => Except.error e
          cases hl : repeatedLen v.toNat a (b.bpos/8) with
          | error e => rfl
          | ok l =>
            dsimp only
            cases pushRun n a l (extra+base) (b.bpos/8) with
            | error e => rfl
            | ok xs => exact ih _ _

/-- Cumulative run allocations remain linear even when the last run
fails. Success fills the array exactly and every length fits five bits. -/
theorem meteredSymLengths_bound {rt : FastTable} (inv : FastBound rt 35 15 0)
    (n k : Nat) (a : Array Nat) (b : BitReader)
    (size : a.size ≤ n) (fields : ∀ x ∈ a, x ≤ 31) :
    let m := meteredSymLengths rt n k a b
    m.work ≤ k * runBudget + 1 + m.cells ∧ m.cells ≤ 2*(n-a.size) ∧
    ∀ xs s, m.out = .ok (xs,s) → xs.size = n ∧ ∀ x ∈ xs, x ≤ 31 := by
  dsimp only
  induction k generalizing a b with
  | zero =>
    rw [meteredSymLengths]
    split
    · exact ⟨by dsimp only; omega,Nat.zero_le _,by intro _ _ h; cases h⟩
    · refine ⟨by dsimp only; omega,Nat.zero_le _,?_⟩
      intro xs s h
      cases h
      exact ⟨by omega,fields⟩
  | succ k ih =>
    rw [meteredSymLengths, Nat.succ_mul]
    split
    · refine ⟨by dsimp only; omega,Nat.zero_le _,?_⟩
      intro xs s h
      cases h
      exact ⟨by omega,fields⟩
    obtain ⟨work,step⟩ := meteredRunStep_bound inv (n := n) (a := a) (by omega) b fields
    unfold RunStepBound at step
    dsimp only
    cases h : (meteredRunStep rt n a b).out with
    | error e =>
      rw [h] at step
      dsimp only at step
      exact ⟨by dsimp only; omega, by dsimp only; omega,by intro _ _ ok; cases ok⟩
    | ok pair =>
      obtain ⟨xs,s⟩ := pair
      rw [h] at step
      obtain ⟨grow,le,c,f⟩ := step
      obtain ⟨w,slots,endOk⟩ := ih xs s le f
      exact ⟨by dsimp only; omega, by dsimp only; omega,endOk⟩

/-- Charge both index tables, the length stream, the array-to-list
conversion and alignment. Stop immediately on every error. -/
def meteredSymbolCodes (n : Nat) (r : Reader) : LineMeter (FastTable × Reader) :=
  let m := meteredRunLengths 35 [] (BitReader.ofReader r .text)
  match m.out with
  | .error e => ⟨m.work,m.cells,.error e⟩
  | .ok (ls,b) =>
    let rt := meteredIndex ls 0 r.pos
    match rt.2 with
    | .error e => ⟨m.work+rt.1,m.cells,.error e⟩
    | .ok t =>
      let z := meteredSymLengths t n n #[] b
      let cost := m.work+rt.1+z.work
      let cells := m.cells+z.cells
      match z.out with
      | .error e => ⟨cost,cells,.error e⟩
      | .ok (a,s) =>
        let u := s.alignToByte
        let st := meteredIndex a.toList 1 (u.bpos/8)
        let total := cost+1+a.size+st.1
        let count := cells+a.size
        match st.2 with
        | .error e => ⟨total,count,.error e⟩
        | .ok ft => ⟨total+1,count,.ok (ft,u.toReader .text)⟩

/-- Uniform cap over symbol counts up to N. -/
def symbolCodesBudget (N : Nat) : Nat :=
  249 + indexBudget 35 15 + N * runBudget + 3*N + indexBudget N 31

/-- Every attempt under the checked count, including truncated run tables,
invalid runs, and either B.3 rejection. The allocation component counts
length cells. Index lists, codes and lookup storage are in the two index
budgets and the resulting FastBound. -/
theorem meteredSymbolCodes_eq {n N : Nat} (count : n ≤ N) (r : Reader) :
    let m := meteredSymbolCodes n r
    m.out = readSymbolCodes n r ∧ m.work ≤ symbolCodesBudget N ∧ m.cells ≤ 70+3*N ∧
    ∀ ft s, readSymbolCodes n r = .ok (ft,s) → FastBound ft N 31 0 := by
  obtain ⟨eq,w,c,f⟩ := meteredRunLengths_eq 35 [] (BitReader.ofReader r .text) (by simp)
  simp only [List.length_nil] at w c f
  simp only [meteredSymbolCodes, readSymbolCodes, bind, Except.bind, pure, Except.pure,
    eq, symbolCodesBudget]
  cases hr : readRunLengths 35 [] (BitReader.ofReader r .text) with
  | error e => exact ⟨rfl,by dsimp only; omega,by dsimp only; omega,by intro _ _ h; cases h⟩
  | ok pair =>
    obtain ⟨ls,b⟩ := pair
    obtain ⟨len,fields⟩ := f ls b hr
    obtain ⟨er,wr,fr⟩ := meteredIndex_eq (ls := ls) (N := 35) (by omega) fields 0 r.pos
    simp only [er]
    cases ht : indexTable ls 0 r.pos with
    | error e => exact ⟨rfl,by dsimp only; omega,by dsimp only; omega,by intro _ _ h; cases h⟩
    | ok t =>
      have inv := fr t ht
      have es := meteredSymLengths_eq inv n n #[] b
      obtain ⟨ws,cs,fs⟩ := meteredSymLengths_bound inv n n #[] b (by simp) (by simp)
      have wc := Nat.mul_le_mul_right runBudget count
      simp only [Array.size_empty, Nat.sub_zero] at cs
      simp only [← es]
      cases hs : (meteredSymLengths t n n #[] b).out with
      | error e => exact ⟨rfl,by dsimp only; omega,by dsimp only; omega,by intro _ _ h; cases h⟩
      | ok pair =>
        obtain ⟨a,s⟩ := pair
        obtain ⟨size,vals⟩ := fs a s hs
        have fit : a.toList.length ≤ N := by simpa [size] using count
        obtain ⟨eu,wu,fu⟩ := meteredIndex_eq fit (P := 31) (by simpa using vals)
          1 (s.alignToByte.bpos/8)
        simp only [eu]
        cases hi : indexTable a.toList 1 (s.alignToByte.bpos/8) with
        | error e => exact ⟨rfl,by dsimp only; omega,by dsimp only; omega,by intro _ _ h; cases h⟩
        | ok ft =>
          refine ⟨rfl,by dsimp only; omega,by dsimp only; omega,?_⟩
          intro _ _ h
          cases h
          exact fu ft hi

/-- The guard before the text segment builds its symbol ID table. -/
theorem text_symbol_codes {L : Limits} {n off : Nat}
    (guarded : L.check .symbolsTotal n .text off = .ok ()) (r : Reader) :
    let m := meteredSymbolCodes n r
    m.out = readSymbolCodes n r ∧ m.work ≤ symbolCodesBudget L.maxSymbolsTotal ∧
    m.cells ≤ 70+3*L.maxSymbolsTotal ∧
    ∀ ft s, readSymbolCodes n r = .ok (ft,s) → FastBound ft L.maxSymbolsTotal 31 0 :=
  meteredSymbolCodes_eq ((L.check_ok_iff ..).mp guarded) r

/-- One line per dictionary symbol, including the one-bit minimum
for the zero- and one-symbol cases. -/
def uniformLines (n len : Nat) : Table :=
  (List.range n).map fun (i : Nat) => ⟨len,0,(i : Int),.normal⟩

/-- The same assignment/default/lookup path used by the standard tables,
with the additional range and map passes of uniformTable. -/
def meteredUniform (n len : Nat) : Nat × FastTable :=
  let f := meteredStandard (uniformLines n len)
  (2*n+f.1,f.2)

/-- Bounds apply also to the empty default of getD if assignment fails. -/
theorem meteredUniform_eq {n len N : Nat} (count : n ≤ N) (width : len ≤ 63) :
    (meteredUniform n len).2 = FastTable.ofCoded (Spec.SymbolDict.uniformTable n len) ∧
    (meteredUniform n len).1 ≤ indexBudget N 63 ∧
    FastBound (FastTable.ofCoded (Spec.SymbolDict.uniformTable n len)) N 63 0 := by
  have size : (uniformLines n len).length ≤ N := by simpa [uniformLines] using count
  have fields : HuffFields (uniformLines n len) 63 0 := by
    intro e he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    exact ⟨width,Nat.zero_le _⟩
  have inv : FastBound (FastTable.ofCoded ((assignCodes (uniformLines n len)).getD [])) N 63 0 := by
    cases h : assignCodes (uniformLines n len) with
    | some cs => exact fields.fast size h
    | none => exact ⟨Nat.zero_le _, by intro x hx; change x ∈ ([] : CodedTable) at hx; contradiction,
                     Nat.min_le_right ..⟩
  obtain ⟨ae,ac,_⟩ := meteredAssign_bounds size (P := 63) (fun e h => (fields e h).1)
  obtain ⟨fe,fc⟩ := meteredFast_eq
    (cs := (assignCodes (uniformLines n len)).getD []) (P := 63) inv.count inv.bits
  simp only [meteredUniform,meteredStandard,ae,indexBudget]
  exact ⟨fe, by omega,inv⟩

/-- The aggregate table is only built in the refinement branch.
The other branch still initializes an empty lookup. -/
def meteredAggCodes (p : SymbolDict.Params) : Nat × FastTable :=
  if p.refAgg then meteredUniform p.total (max p.codeLen 1)
  else meteredFast []

/-- Actual Table 17 symbol codes under the dictionary guards. -/
theorem meteredAggCodes_eq {L : Limits} {hd : SymbolDictHeader} {inputs : Array Bitmap}
    {off : Nat} (checked : SymbolDict.checkDict L hd inputs.size off = .ok ()) :
    let p := SymbolDict.Params.ofHeader hd inputs (some L)
    (meteredAggCodes p).2 = (SymbolDict.aggTables p).symCodes ∧
    (meteredAggCodes p).1 ≤ indexBudget L.maxSymbolsTotal 63 ∧
    FastBound (SymbolDict.aggTables p).symCodes L.maxSymbolsTotal 63 0 := by
  obtain ⟨_,_,cnt,w⟩ := (checkDict_iff ..).mp checked
  let p := SymbolDict.Params.ofHeader hd inputs (some L)
  have size : p.total ≤ L.maxSymbolsTotal := cnt
  have width : p.codeLen ≤ 63 := w
  simp only [meteredAggCodes, SymbolDict.aggTables]
  split
  · exact meteredUniform_eq size (len := max p.codeLen 1) (by omega)
  · obtain ⟨e,c⟩ := meteredFast_eq (cs := []) (N := L.maxSymbolsTotal) (P := 63)
      (Nat.zero_le _) (by change 0 ≤ _; exact Nat.zero_le _)
    exact ⟨e, Nat.le_trans c (Nat.le_add_left ..),
      Nat.zero_le _, by intro x hx; change x ∈ ([] : CodedTable) at hx; contradiction,
      Nat.min_le_right ..⟩

end JBIG2.Resources
