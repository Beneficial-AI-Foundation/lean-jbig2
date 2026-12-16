import JBIG2Spec.Resources.HuffFast

/-!
# Resource bounds for code table segments and standard tables (Plan §4 S3)

B.2 counts guard visits, attempted bit reads and cumulative line-list cells,
including both append copies. Header work counts fixed-width field operations
and flag decoding. B.3 and B.4 use the assignment and lookup meters, with
separate bounds on retained lookup storage. Costs describe logical operations.
-/

namespace JBIG2.Resources

open Spec.Huffman Spec.HuffmanEquiv Huffman

/-- Cumulative line-list allocations are kept separately from total work. -/
structure LineMeter (α : Type) where
  /-- Work through return or first error. -/
  work : Nat
  /-- List cells used by the B.2 line parser, including temporary lists. -/
  cells : Nat
  /-- Exact diagnostic or successful parse. -/
  out : Except Error α

/-- B.2 step 5. Only successful recursive returns cons a line. -/
def meteredNormals (M ps rs : Nat) (high : Int) :
    Nat → BitReader → Int → LineMeter (Table × BitReader)
  | k, b, cur =>
    if high ≤ cur then ⟨1, 0, .ok ([], b)⟩
    else match k with
      | 0 => ⟨1, 0, .error (Error.limitExceeded .huffmanLines .huffman (b.bpos / 8) (M+1) M)⟩
      | n+1 =>
        let p := meteredRead b 0 ps
        match p.2 with
        | .error e => ⟨1+p.1, 0, .error e⟩
        | .ok (v,s) =>
          let r := meteredRead s 0 rs
          match r.2 with
          | .error e => ⟨1+p.1+r.1, 0, .error e⟩
          | .ok (w,t) =>
            let m := meteredNormals M ps rs high n t (cur + 2 ^ w)
            match m.out with
            | .error e => ⟨1+p.1+r.1+m.work, m.cells, .error e⟩
            | .ok (xs,u) => ⟨1+p.1+r.1+m.work+1, m.cells+1, .ok (⟨v,w,cur,.normal⟩ :: xs,u)⟩

/-- At most 16 bit attempts, one guard and one cons per line, plus
a final stop or budget check. No success premise on the loop. -/
theorem meteredNormals_eq (M ps rs : Nat) (high : Int) (k : Nat) (b : BitReader) (cur : Int)
    (hp : ps ≤ 8) (hr : rs ≤ 8) :
    let m := meteredNormals M ps rs high k b cur
    m.out = readNormalLines M ps rs high k b cur ∧ m.work ≤ 18*k+1 ∧ m.cells ≤ k := by
  dsimp only
  induction k generalizing b cur with
  | zero =>
    rw [meteredNormals, readNormalLines]
    split <;> exact ⟨rfl, Nat.le_refl _, Nat.le_refl _⟩
  | succ k ih =>
    rw [meteredNormals, readNormalLines]
    split
    · exact ⟨rfl, by dsimp; omega, Nat.zero_le _⟩
    obtain ⟨pe,pc⟩ := meteredRead_eq b ps
    simp only [pe]
    cases b.readBits ps with
    | error e => exact ⟨rfl, by dsimp only; omega, Nat.zero_le _⟩
    | ok a =>
      obtain ⟨v,s⟩ := a
      obtain ⟨re,rc⟩ := meteredRead_eq s rs
      simp only [re]
      cases s.readBits rs with
      | error e => exact ⟨rfl, by dsimp only; omega, Nat.zero_le _⟩
      | ok a =>
        obtain ⟨w,t⟩ := a
        obtain ⟨eq,cost,size⟩ := ih t (cur + 2 ^ w)
        simp only [eq]
        cases readNormalLines M ps rs high k t (cur + 2 ^ w) with
        | error e => exact ⟨rfl, by dsimp only; omega, Nat.le_succ_of_le size⟩
        | ok a =>
          obtain ⟨xs,u⟩ := a
          exact ⟨rfl, by dsimp only; omega, Nat.succ_le_succ size⟩

/-- The fixed two-line list, possible OOB singleton and copied left operands
of the two appends in userTable. -/
def finishCells (hd : CodeTableHeader) (ns : Table) : Nat :=
  2 + hd.oob.toNat + ns.length + (ns.length + 2)

/-- Reserve the fixed lines before any input is touched. Their prefixes
are read only after the normal-line loop has succeeded. -/
def meteredUserLines (L : Limits) (hd : CodeTableHeader) (b : BitReader) :
    LineMeter (Table × BitReader) :=
  let fixed := 2 + hd.oob.toNat
  if fixed ≤ L.maxHuffmanLines then
    let m := meteredNormals L.maxHuffmanLines hd.prefixSize hd.rangeSize hd.high
      (L.maxHuffmanLines - fixed) b hd.low
    match m.out with
    | .error e => ⟨1+m.work, m.cells, .error e⟩
    | .ok (ns,s) =>
      let lo := meteredRead s 0 hd.prefixSize
      match lo.2 with
      | .error e => ⟨1+m.work+lo.1, m.cells, .error e⟩
      | .ok (pl,t) =>
        let up := meteredRead t 0 hd.prefixSize
        match up.2 with
        | .error e => ⟨1+m.work+lo.1+up.1, m.cells, .error e⟩
        | .ok (pu,u) =>
          let work := 1+m.work+lo.1+up.1+1
          let make := finishCells hd ns
          if hd.oob then
            let o := meteredRead u 0 hd.prefixSize
            match o.2 with
            | .error e => ⟨work+o.1, m.cells, .error e⟩
            | .ok (po,v) => ⟨work+o.1+make, m.cells+make, .ok (userTable hd ns pl pu po,v)⟩
          else ⟨work+make, m.cells+make, .ok (userTable hd ns pl pu 0,u)⟩
  else ⟨1, 0, .error (Error.limitExceeded .huffmanLines .huffman (b.bpos / 8) fixed L.maxHuffmanLines)⟩

/-- Failure after normal lines (e.g. truncated OOB) still pays for their cells.
Two append copies and their fixed tails fit within three cells per allowed line. -/
theorem meteredUserLines_eq (L : Limits) (hd : CodeTableHeader) (b : BitReader)
    (wf : hd.WF) :
    let m := meteredUserLines L hd b
    m.out = parseUserLines L hd b ∧
    m.work ≤ 20 * L.maxHuffmanLines + 3 ∧ m.cells ≤ 3 * L.maxHuffmanLines := by
  unfold meteredUserLines parseUserLines
  dsimp only
  split
  · rename_i fixed
    have hp := wf.2.1
    obtain ⟨eq,w,c⟩ := meteredNormals_eq L.maxHuffmanLines hd.prefixSize hd.rangeSize hd.high
      (L.maxHuffmanLines - (2 + hd.oob.toNat)) b hd.low hp wf.2.2.2.1
    rw [eq]
    cases hn : readNormalLines L.maxHuffmanLines hd.prefixSize hd.rangeSize hd.high
        (L.maxHuffmanLines - (2 + hd.oob.toNat)) b hd.low with
    | error e => exact ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩
    | ok pair =>
      obtain ⟨ns,s⟩ := pair
      have len := (readNormalLines_spec _ _ _ _ _ _ _ _ _ hn).2.2
      obtain ⟨le,lc⟩ := meteredRead_eq s hd.prefixSize
      simp only [le]
      cases s.readBits hd.prefixSize with
      | error e => exact ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩
      | ok pair =>
        obtain ⟨pl,t⟩ := pair
        obtain ⟨ue,uc⟩ := meteredRead_eq t hd.prefixSize
        simp only [ue]
        cases t.readBits hd.prefixSize with
        | error e => exact ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩
        | ok pair =>
          obtain ⟨pu,u⟩ := pair
          simp only
          split
          · obtain ⟨oe,oc⟩ := meteredRead_eq u hd.prefixSize
            rw [oe]
            cases u.readBits hd.prefixSize with
            | error e => exact ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩
            | ok pair =>
              obtain ⟨po,v⟩ := pair
              exact ⟨rfl, by dsimp only [finishCells]; omega, by dsimp only [finishCells]; omega⟩
          · exact ⟨rfl, by dsimp only [finishCells]; omega, by dsimp only [finishCells]; omega⟩
  · exact ⟨rfl, by dsimp; omega, Nat.zero_le _⟩

/-- Count the flag read, flag check and signed endpoints, stopping at errors. -/
def meteredCodeHeader (r : Reader) : Nat × Except Error (CodeTableHeader × Reader) :=
  match r.u8 with
  | .error e => (1,.error e)
  | .ok (f,s) =>
    match decodeCodeTableFlags r.stage r.pos f with
    | .error e => (2,.error e)
    | .ok (oob,prefixSize,rangeSize) =>
      match s.i32 with
      | .error e => (3,.error e)
      | .ok (low,t) =>
        match t.i32 with
        | .error e => (4,.error e)
        | .ok (high,u) => (4,.ok ({oob,prefixSize,rangeSize,low,high},u))

/-- Includes every partial-header failure. -/
theorem meteredCodeHeader_eq (r : Reader) :
    (meteredCodeHeader r).2 = parseCodeTableHeader r ∧ (meteredCodeHeader r).1 ≤ 4 := by
  simp only [meteredCodeHeader, parseCodeTableHeader, bind, Except.bind, pure, Except.pure]
  cases r.u8 with
  | error e => exact ⟨rfl, by change 1 ≤ 4; decide⟩
  | ok a =>
    obtain ⟨f,s⟩ := a
    dsimp only
    cases decodeCodeTableFlags r.stage r.pos f with
    | error e => exact ⟨rfl, by change 2 ≤ 4; decide⟩
    | ok a =>
      obtain ⟨o,p,q⟩ := a
      dsimp only
      cases s.i32 with
      | error e => exact ⟨rfl, by change 3 ≤ 4; decide⟩
      | ok a =>
        obtain ⟨l,t⟩ := a
        dsimp only
        cases t.i32 with
        | error e => exact ⟨rfl,Nat.le_refl _⟩
        | ok a => obtain ⟨h,u⟩ := a; exact ⟨rfl,Nat.le_refl _⟩

/-- Complete code-table segment including the assignment rejection and
a final reader conversion on success. -/
def meteredCodeTable (L : Limits) (r : Reader) : LineMeter (Table × FastTable × Reader) :=
  let h := meteredCodeHeader r
  match h.2 with
  | .error e => ⟨h.1, 0, .error e⟩
  | .ok (hd,s) =>
    let m := meteredUserLines L hd (BitReader.ofReader s .huffman)
    match m.out with
    | .error e => ⟨h.1+m.work, m.cells, .error e⟩
    | .ok (t,b) =>
      let f := meteredTable t
      let cost := h.1 + m.work + f.1
      match f.2 with
      | none => ⟨cost,m.cells,.error (Error.malformed .huffman s.pos 53 7)⟩
      | some ft => ⟨cost+1,m.cells,.ok (t,ft,b.toReader r.stage)⟩

/-- Work cap for a code-table segment with at most N lines. -/
def codeTableBudget (N : Nat) : Nat :=
  20 * N + 8 + assignmentBudget N maxPrefLen + fastBudget N maxPrefLen

/-- Unconditional parse bound and output invariant for storage and B.4. -/
theorem meteredCodeTable_eq (L : Limits) (r : Reader) :
    let m := meteredCodeTable L r
    m.out = parseCodeTable L r ∧ m.work ≤ codeTableBudget L.maxHuffmanLines ∧
    m.cells ≤ 3 * L.maxHuffmanLines ∧
    ∀ t ft s, parseCodeTable L r = .ok (t,ft,s) →
      t.length ≤ L.maxHuffmanLines ∧ HuffFields t maxPrefLen 255 ∧
      FastBound ft L.maxHuffmanLines maxPrefLen 255 := by
  obtain ⟨he,hc⟩ := meteredCodeHeader_eq r
  simp only [meteredCodeTable, he, parseCodeTable, codeTableBudget]
  cases hs : parseCodeTableHeader r with
  | error e => exact ⟨rfl, by dsimp only; omega, Nat.zero_le _, by intro _ _ _ ok; cases ok⟩
  | ok pair =>
    obtain ⟨hd,s⟩ := pair
    have wf := (parseCodeTableHeader_spec hs).2
    obtain ⟨er,w,c⟩ := meteredUserLines_eq L hd (BitReader.ofReader s .huffman) wf
    simp only [er]
    cases hm : parseUserLines L hd (BitReader.ofReader s .huffman) with
    | error e => exact ⟨rfl, by dsimp only; omega, c, by intro _ _ _ ok; cases ok⟩
    | ok pair =>
      obtain ⟨t,b⟩ := pair
      obtain ⟨len,fields⟩ := user_fields wf hm
      obtain ⟨fe,fc,valid⟩ := meteredTable_eq fields len
      simp only [fe, FastTable.ofTable]
      cases ha : assignCodes t with
      | none => exact ⟨rfl, by dsimp only [Option.map]; omega, c, by intro _ _ _ ok; cases ok⟩
      | some cs =>
        refine ⟨rfl, by dsimp only [Option.map]; omega, c, ?_⟩
        intro _ _ _ ok
        cases ok
        exact ⟨len, fields, valid _ (by simp [FastTable.ofTable, ha])⟩

/-- User tables are ready for bounded lookup on arbitrary subsequent input. -/
theorem user_decode {L : Limits} {r s : Reader} {t : Table} {ft : FastTable}
    (ok : parseCodeTable L r = .ok (t,ft,s)) (b : BitReader) :
    (meteredDecode ft b).2 = ft.decode b ∧
    (meteredDecode ft b).1 ≤ huffReadBudget L.maxHuffmanLines 255 ∧
    HuffAdvance b maxPrefLen 255 (ft.decode b) :=
  (((meteredCodeTable_eq L r).2.2.2 t ft s ok).2.2).decode b

/-- Check line counts and both field widths on the actual B.1–B.15 lists. -/
theorem standard_fields {t : Table} (mem : t ∈ standardTables) :
    t.length ≤ 22 ∧ HuffFields t 9 32 := by
  have check : (standardTables.all fun a =>
      decide (a.length ≤ 22) && a.all fun l =>
        decide (l.prefLen ≤ 9) && decide (l.rangeLen ≤ 32)) = true := by decide +kernel
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at check
  exact check _ mem

/-- Match the getD used in standardFastTables, including its default. -/
def meteredStandard (t : Table) : Nat × FastTable :=
  let a := meteredAssign t
  let f := meteredFast (a.2.getD [])
  (a.1 + f.1, f.2)

/-- Per-table budget, also bounding the stored code lengths and key count. -/
theorem meteredStandard_eq {t : Table} (mem : t ∈ standardTables) :
    (meteredStandard t).2 = FastTable.ofCoded ((assignCodes t).getD []) ∧
    (meteredStandard t).1 ≤ assignmentBudget 22 9 + fastBudget 22 9 ∧
    FastBound (FastTable.ofCoded ((assignCodes t).getD [])) 22 9 32 := by
  obtain ⟨size,fields⟩ := standard_fields mem
  obtain ⟨ae,ac,_⟩ := meteredAssign_bounds size
    (P := 9) (fun l h => (fields l h).1)
  have inv : FastBound (FastTable.ofCoded ((assignCodes t).getD [])) 22 9 32 := by
    cases h : assignCodes t with
    | some cs => exact fields.fast size h
    | none => exact ⟨Nat.zero_le _, by intro x hx; change x ∈ ([] : CodedTable) at hx; contradiction,
                     Nat.min_le_right ..⟩
  obtain ⟨fe,fc⟩ := meteredFast_eq (cs := (assignCodes t).getD []) (P := 9) inv.count inv.bits
  simp only [meteredStandard, ae]
  exact ⟨fe,Nat.add_le_add ac fc,inv⟩

/-- One map-cell and one array slot per table in the one-time construction. -/
def meteredStandards (ts : List Table) : Nat × Array FastTable :=
  let ms := ts.map meteredStandard
  ((ms.map Prod.fst).sum + 2 * ts.length, (ms.map Prod.snd).toArray)

private theorem standard_list (ts : List Table) (sub : ∀ t ∈ ts, t ∈ standardTables) :
    ((ts.map meteredStandard).map Prod.fst).sum ≤
      ts.length * (assignmentBudget 22 9 + fastBudget 22 9) ∧
    (ts.map meteredStandard).map Prod.snd =
      ts.map fun t => FastTable.ofCoded ((assignCodes t).getD []) := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    obtain ⟨e,c,_⟩ := meteredStandard_eq (sub t (by simp))
    obtain ⟨w,h⟩ := ih (fun a ha => sub a (List.mem_cons_of_mem _ ha))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul,e,h]
    exact ⟨by rw [Nat.add_comm]; exact Nat.add_le_add w c, trivial⟩

/-- The entire standard table array, charged once. -/
theorem meteredStandards_eq :
    (meteredStandards standardTables).2 = standardFastTables ∧
    (meteredStandards standardTables).1 ≤ 15 * (assignmentBudget 22 9 + fastBudget 22 9) + 30 ∧
    standardFastTables.size = 15 := by
  obtain ⟨w,e⟩ := standard_list standardTables (fun _ h => h)
  have len : standardTables.length = 15 := rfl
  simp only [meteredStandards, e, standardFastTables, List.size_toArray, List.length_map, len]
  rw [len] at w
  exact ⟨trivial, Nat.add_le_add_right w 30, trivial⟩

/-- Every successful standardFast selection inherits the construction
bounds. This also covers the production indexing convention at n = 0. -/
theorem standard_fast {n : Nat} {ft : FastTable} (ok : standardFast n = some ft) :
    FastBound ft 22 9 32 := by
  simp only [standardFast, standardFastTables, List.getElem?_toArray, List.getElem?_map] at ok
  cases h : standardTables[n-1]? with
  | none => simp [h] at ok
  | some t =>
    rw [h] at ok
    cases ok
    exact (meteredStandard_eq (List.mem_of_getElem? h)).2.2

/-- No input limits are needed to decode a value using a standard table. -/
theorem standard_decode {n : Nat} {ft : FastTable} (ok : standardFast n = some ft)
    (b : BitReader) :
    (meteredDecode ft b).2 = ft.decode b ∧
    (meteredDecode ft b).1 ≤ huffReadBudget 22 32 ∧
    HuffAdvance b 9 32 (ft.decode b) :=
  (standard_fast ok).decode b


/-- Bound the exponent and next lower endpoint at every recursive step,
including when the next call fails. The initial lower bound follows from
the signed header, and the conclusion preserves it. -/
theorem normal_increment {hd : CodeTableHeader} (wf : hd.WF)
    {cur : Int} (lo : -2147483648 ≤ cur) (go : ¬ hd.high ≤ cur)
    {b s : BitReader} {w : Nat} (read : b.readBits hd.rangeSize = .ok (w,s)) :
    w ≤ 255 ∧ -2147483648 ≤ cur + 2 ^ w ∧ cur + 2 ^ w < 2147483648 + 2 ^ 255 := by
  have cap : w < 2 ^ 8 := Nat.lt_of_lt_of_le (readBits_spec read).2.2.1
    (Nat.pow_le_pow_right (by decide) wf.2.2.2.1)
  have e : w ≤ 255 := by omega
  have p := Nat.pow_le_pow_right (by decide : 0 < 2) e
  have eq : (2 : Int) ^ w = ↑((2 : Nat) ^ w) := by simp
  have hi := wf.2.2.2.2.2.2.2
  rw [eq]
  exact ⟨e, Int.le_trans lo (Int.le_add_of_nonneg_right (Int.natCast_nonneg _)), by omega⟩

end JBIG2.Resources
