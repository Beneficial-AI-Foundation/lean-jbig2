import JBIG2Spec.Resources.Text

/-!
# Referred symbols and Huffman tables (T.88 7.4.2, 7.4.3)

Reference projections count each input entry and retain at most one list
cell per entry. Count runs before the symbol limit check. Gathering charges
each array append for its entire output, including the prefix even when
storage can be reused. The packed bitmaps themselves are shared.

Selectors count each dispatch and each inspected list node, including a
failed access. Standard tables are shared and indexed by array lookup.
-/

namespace JBIG2.Resources

open Huffman (FastTable)
open Referred (dicts tables numSymbols symbols)

variable {L : Limits} {rs : List Referred} {α β : Type}

/-- Storage facts needed from the segment store, including on failed guards. -/
structure ReferredInputs (L : Limits) (rs : List Referred) : Prop where
  count : rs.length ≤ L.maxReferredSegments
  dict : ∀ d, .dict d ∈ rs → d.symbols.size ≤ L.maxSymbolsTotal ∧
    ∀ b ∈ d.symbols, Fits L b
  table : ∀ t, .table t ∈ rs → TextTable L t

/-- One visit for each application of the projection. -/
def meterProjection (f : α → Option β) : List α → Nat × List β
  | [] => (0, [])
  | a :: as =>
    let m := meterProjection f as
    (m.1 + 1, match f a with | some b => b :: m.2 | none => m.2)

theorem meterProjection_eq (f : α → Option β) (xs : List α) :
    (meterProjection f xs).1 = xs.length ∧ (meterProjection f xs).2 = xs.filterMap f ∧
    (xs.filterMap f).length ≤ xs.length := by
  induction xs with
  | nil => exact ⟨rfl, rfl, Nat.le_refl _⟩
  | cons x xs ih =>
    cases hx : f x <;>
      simp only [meterProjection, hx, ih.1, ih.2.1, List.filterMap_cons, List.length_cons, true_and] <;>
      have := ih.2.2 <;> omega

theorem ReferredInputs.dicts (h : ReferredInputs L rs) :
    (Referred.dicts rs).length ≤ L.maxReferredSegments ∧
    ∀ d ∈ Referred.dicts rs, d.symbols.size ≤ L.maxSymbolsTotal ∧
      ∀ b ∈ d.symbols, Fits L b := by
  unfold Referred.dicts
  refine ⟨Nat.le_trans (meterProjection_eq _ rs).2.2 h.count, ?_⟩
  intro d mem
  obtain ⟨x,hx,eq⟩ := List.mem_filterMap.mp mem
  cases x <;> cases eq
  exact h.dict _ hx

theorem ReferredInputs.tables (h : ReferredInputs L rs) :
    (Referred.tables rs).length ≤ L.maxReferredSegments ∧
    ∀ t ∈ Referred.tables rs, TextTable L t := by
  unfold Referred.tables
  refine ⟨Nat.le_trans (meterProjection_eq _ rs).2.2 h.count, ?_⟩
  intro t mem
  obtain ⟨x,hx,eq⟩ := List.mem_filterMap.mp mem
  cases x <;> cases eq
  exact h.table _ hx

/-- Count only array lengths, even when the sum will be rejected. -/
def meterSymbolCount : List SymbolDictionary → Nat → Nat × Nat
  | [], n => (0,n)
  | d :: ds, n =>
    let m := meterSymbolCount ds (n + d.symbols.size)
    (m.1 + 1, m.2)

def countFold (ds : List SymbolDictionary) (n : Nat) :=
  ds.foldl (fun n d => n + d.symbols.size) n

theorem meterSymbolCount_eq (ds : List SymbolDictionary) (n : Nat) :
    meterSymbolCount ds n = (ds.length, countFold ds n) := by
  induction ds generalizing n with
  | nil => rfl
  | cons d ds ih => rw [meterSymbolCount, ih]; rfl

theorem countFold_bounds (ds : List SymbolDictionary) (n : Nat)
    (h : ∀ d ∈ ds, d.symbols.size ≤ L.maxSymbolsTotal) :
    n ≤ countFold ds n ∧ countFold ds n ≤ n + ds.length * L.maxSymbolsTotal := by
  induction ds generalizing n with
  | nil => simp [countFold]
  | cons d ds ih =>
    have := ih (n + d.symbols.size) (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have hd := h d (by simp)
    change n ≤ countFold ds (n + d.symbols.size) ∧ countFold ds (n + d.symbols.size) ≤ _
    rw [List.length_cons, Nat.succ_mul]
    omega

/-- The count phase has a separate cost bound before the total is checked. -/
def referredCount (rs : List Referred) : Nat × Nat :=
  let m := meterSymbolCount (dicts rs) 0
  (rs.length + m.1, m.2)

theorem referredCount_eq (rs : List Referred) : (referredCount rs).2 = numSymbols rs := by
  rw [referredCount, meterSymbolCount_eq]
  rfl

theorem ReferredInputs.count_bounds (h : ReferredInputs L rs) :
    (referredCount rs).1 ≤ 2 * L.maxReferredSegments ∧
    numSymbols rs ≤ L.maxReferredSegments * L.maxSymbolsTotal := by
  obtain ⟨length, post⟩ := h.dicts
  have bound := (countFold_bounds (L := L) (Referred.dicts rs) 0 (fun d hd => (post d hd).1)).2
  rw [Nat.zero_add] at bound
  simp only [referredCount, meterSymbolCount_eq]
  exact ⟨by have := h.count; omega, Nat.le_trans bound (Nat.mul_le_mul_right _ length)⟩

/-- Count each appended array at full logical size, including any copied prefix. -/
def meterAppends : List SymbolDictionary → Array Bitmap → Nat × Array Bitmap
  | [], acc => (0,acc)
  | d :: ds, acc =>
    let a := acc ++ d.symbols
    let m := meterAppends ds a
    (1 + a.size + m.1, m.2)

theorem meterAppends_eq (ds : List SymbolDictionary) (acc : Array Bitmap) :
    (meterAppends ds acc).2 = ds.foldl (fun a d => a ++ d.symbols) acc ∧
    (meterAppends ds acc).2.size = countFold ds acc.size := by
  induction ds generalizing acc with
  | nil => exact ⟨rfl,rfl⟩
  | cons d ds ih =>
    obtain ⟨eq, size⟩ := ih (acc ++ d.symbols)
    rw [Array.size_append] at size
    exact ⟨eq, size⟩

theorem meterAppends_bound (ds : List SymbolDictionary) (acc : Array Bitmap)
    (fits : ∀ d ∈ ds, ∀ b ∈ d.symbols, Fits L b) (init : ∀ b ∈ acc, Fits L b)
    (lim : countFold ds acc.size ≤ L.maxSymbolsTotal) :
    (meterAppends ds acc).1 ≤ ds.length * (1 + L.maxSymbolsTotal) ∧
    ∀ b ∈ (meterAppends ds acc).2, Fits L b := by
  induction ds generalizing acc with
  | nil => exact ⟨Nat.zero_le _, init⟩
  | cons d ds ih =>
    have full : countFold ds (acc ++ d.symbols).size ≤ L.maxSymbolsTotal := by
      rw [Array.size_append]
      exact lim
    have cap (a : Array Bitmap) (xs : List SymbolDictionary)
        (h : countFold xs a.size ≤ L.maxSymbolsTotal) : a.size ≤ L.maxSymbolsTotal := by
      suffices ∀ n, n ≤ countFold xs n from Nat.le_trans (this _) h
      clear h
      induction xs with
      | nil => exact fun _ => Nat.le_refl _
      | cons x xs ih =>
        exact fun n => Nat.le_trans (Nat.le_add_right _ x.symbols.size) (ih _)
    obtain ⟨work, post⟩ := ih (acc ++ d.symbols) (fun x hx => fits x (by simp [hx]))
      (fun b hb => (Array.mem_append.mp hb).elim (init b) (fits d (by simp) b)) full
    refine ⟨?_, post⟩
    have := cap _ _ full
    simp only [meterAppends, List.length_cons, Nat.succ_mul]
    omega

def referredSymbols (rs : List Referred) : Nat × Array Bitmap :=
  let m := meterAppends (dicts rs) #[]
  (rs.length + m.1, m.2)

theorem referredSymbols_eq (rs : List Referred) :
    (referredSymbols rs).2 = symbols rs ∧ (symbols rs).size = numSymbols rs := by
  obtain ⟨eq, size⟩ := meterAppends_eq (dicts rs) #[]
  rw [eq] at size
  exact ⟨eq, size⟩

def gatherBudget (L : Limits) : Nat :=
  L.maxReferredSegments + L.maxReferredSegments * (1 + L.maxSymbolsTotal)

theorem ReferredInputs.gather (h : ReferredInputs L rs) {stage : Stage} {off : Nat}
    (ok : L.check .symbolsTotal (numSymbols rs) stage off = .ok ()) :
    (referredSymbols rs).1 ≤ gatherBudget L ∧ (symbols rs).size ≤ L.maxSymbolsTotal ∧
    ∀ b ∈ symbols rs, Fits L b := by
  have total : numSymbols rs ≤ L.maxSymbolsTotal := (L.check_ok_iff ..).mp ok
  obtain ⟨length, post⟩ := h.dicts
  obtain ⟨w, f⟩ := meterAppends_bound (Referred.dicts rs) #[]
    (fun d hd => (post d hd).2) (by simp) total
  rw [(meterAppends_eq ..).1] at f
  exact ⟨Nat.add_le_add h.count (Nat.le_trans w (Nat.mul_le_mul_right _ length)),
    by rw [(referredSymbols_eq rs).2]; exact total, f⟩

/-- Exact cons visits and result of the selector's indexed lookup. -/
def meterIndex : List FastTable → Nat → Nat × Option FastTable
  | [], _ => (0,none)
  | x :: _, 0 => (1,some x)
  | _ :: xs, k+1 =>
    let m := meterIndex xs k
    (m.1 + 1,m.2)

theorem meterIndex_eq (ts : List FastTable) (k : Nat) :
    (meterIndex ts k).2 = ts[k]? ∧ (meterIndex ts k).1 ≤ ts.length ∧
    (meterIndex ts k).1 ≤ k+1 := by
  induction ts generalizing k with
  | nil => simp [meterIndex]
  | cons t ts ih =>
    cases k with
    | zero => simp [meterIndex]
    | succ k =>
      obtain ⟨eq, a, b⟩ := ih k
      simp only [meterIndex, eq, List.getElem?_cons_succ, List.length_cons, true_and]
      omega

structure SelectorMeter (α : Type) where
  work : Nat
  out : Except Error α

def SelectorMeter.done (x : α) : SelectorMeter α := ⟨0,.ok x⟩

/-- Errors terminate selection immediately. Only a user lookup traverses
the referred tables. The continuation gets the production selector's index. -/
def pickTable (stage : Stage) (ts : List FastTable) (off : Nat) (user : Bool)
    (std k : Nat) (next : FastTable → Nat → SelectorMeter α) : SelectorMeter α :=
  let cost := 1 + (if user then (meterIndex ts k).1 else 0)
  match selectTable stage ts off user std k with
  | .error e => ⟨cost,.error e⟩
  | .ok (t,j) =>
    let m := next t j
    ⟨cost + m.work, m.out⟩

theorem pickTable_eq (stage : Stage) (ts : List FastTable) (off : Nat) (user : Bool)
    (std k : Nat) (next : FastTable → Nat → SelectorMeter α) :
    (pickTable stage ts off user std k next).out =
      (do let (t,j) ← selectTable stage ts off user std k
          (next t j).out) := by
  unfold pickTable
  cases selectTable stage ts off user std k with
  | error => rfl
  | ok pair => cases pair; rfl

/-- Both a referred table and a successful standard lookup meet the common
decode budget. -/
theorem selectTable_bound {ts : List FastTable} (ht : ∀ t ∈ ts, TextTable L t)
    {stage : Stage} {off : Nat} {user : Bool} {std k j : Nat} {t : FastTable}
    (ok : selectTable stage ts off user std k = .ok (t,j)) :
    TextTable L t ∧ j = k + user.toNat := by
  unfold selectTable at ok
  cases user with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, standardTable, bind, Except.bind,
      pure, Except.pure] at ok
    cases eq : Huffman.standardFast std with
    | none => rw [eq] at ok; cases ok
    | some ft =>
      rw [eq] at ok
      cases ok
      exact ⟨TextTable.standard L eq, rfl⟩
  | true =>
    simp only [↓reduceIte] at ok
    split at ok
    · rename_i eq
      cases ok
      exact ⟨ht _ (List.mem_of_getElem? eq), rfl⟩
    · cases ok

def selectorBudget (L : Limits) (n : Nat) := n * (1 + L.maxReferredSegments)

def SelectionBound (L : Limits) (n : Nat) (P : α → Prop) (m : SelectorMeter α) : Prop :=
  m.work ≤ selectorBudget L n ∧ ∀ t, m.out = .ok t → P t

theorem SelectionBound.done {P : α → Prop} {x : α} (h : P x) :
    SelectionBound L 0 P (.done x) := by
  exact ⟨Nat.zero_le _, fun _ ok => by cases ok; exact h⟩

theorem SelectionBound.pick {ts : List FastTable} (ht : ts.length ≤ L.maxReferredSegments ∧
    ∀ t ∈ ts, TextTable L t) {stage : Stage} {off : Nat} {user : Bool} {std k n : Nat}
    {P : α → Prop} {next : FastTable → Nat → SelectorMeter α}
    (post : ∀ t j, TextTable L t → SelectionBound L n P (next t j)) :
    SelectionBound L (n+1) P (pickTable stage ts off user std k next) := by
  have w : (if user then (meterIndex ts k).1 else 0) ≤ L.maxReferredSegments := by
    split
    · exact Nat.le_trans (meterIndex_eq ts k).2.1 ht.1
    · exact Nat.zero_le _
  unfold pickTable
  dsimp only
  split
  · exact ⟨by simp only [selectorBudget, Nat.succ_mul]; omega, fun _ h => by cases h⟩
  · rename_i t j ok
    obtain ⟨a,b⟩ := post t j (selectTable_bound ht.2 ok).1
    refine ⟨?_, b⟩
    unfold selectorBudget at *
    simp only [Nat.succ_mul]
    omega

structure DictTables (L : Limits) (tb : SymbolDict.HuffTables) : Prop where
  dh : TextTable L tb.dh
  dw : TextTable L tb.dw
  bmSize : TextTable L tb.bmSize
  aggInst : TextTable L tb.aggInst

def meterDictSelect (fl : SymbolDictFlags) (ts : List FastTable) (off : Nat) :
    SelectorMeter SymbolDict.HuffTables :=
  let sel := pickTable (α := SymbolDict.HuffTables) .symbolDict ts off
  sel (fl.huffDH == 3) (if fl.huffDH == 1 then 5 else 4) 0 fun dh k =>
  sel (fl.huffDW == 3) (if fl.huffDW == 1 then 3 else 2) k fun dw k =>
  sel fl.huffBMSize 1 k fun bmSize k =>
  sel fl.huffAggInst 1 k fun aggInst _ =>
  .done { dh, dw, bmSize, aggInst }

theorem meterDictSelect_eq (fl : SymbolDictFlags) (ts : List FastTable) (off : Nat) :
    (meterDictSelect fl ts off).out = SymbolSegment.selectTables fl ts off := by
  simp only [meterDictSelect, pickTable_eq, SymbolSegment.selectTables, SelectorMeter.done]
  rfl

theorem ReferredInputs.dictSelect (h : ReferredInputs L rs) (fl : SymbolDictFlags)
    (off : Nat) :
    SelectionBound L 4 (DictTables L) (meterDictSelect fl (Referred.tables rs) off) := by
  unfold meterDictSelect
  apply SelectionBound.pick h.tables
  intro _ _ dh
  apply SelectionBound.pick h.tables
  intro _ _ dw
  apply SelectionBound.pick h.tables
  intro _ _ bm
  apply SelectionBound.pick h.tables
  intro _ _ agg
  exact .done ⟨dh, dw, bm, agg⟩

def meterTextSelect (hf : TextHuffFlags) (ts : List FastTable) (off : Nat)
    (symCodes : FastTable) : SelectorMeter Text.HuffTables :=
  let sel := pickTable (α := Text.HuffTables) .text ts off
  let rd (c : Nat) := if c == 1 then 15 else 14
  sel (hf.fs == 3) (if hf.fs == 1 then 7 else 6) 0 fun fs k =>
  sel (hf.ds == 3) (8 + hf.ds) k fun ds k =>
  sel (hf.dt == 3) (11 + hf.dt) k fun dt k =>
  sel (hf.rdw == 3) (rd hf.rdw) k fun rdw k =>
  sel (hf.rdh == 3) (rd hf.rdh) k fun rdh k =>
  sel (hf.rdx == 3) (rd hf.rdx) k fun rdx k =>
  sel (hf.rdy == 3) (rd hf.rdy) k fun rdy k =>
  sel (hf.rsize == 1) 1 k fun rsize _ =>
  .done { fs, ds, dt, rdw, rdh, rdx, rdy, rsize, symCodes }

theorem meterTextSelect_eq (hf : TextHuffFlags) (ts : List FastTable) (off : Nat)
    (symCodes : FastTable) :
    (meterTextSelect hf ts off symCodes).out = TextSegment.selectTables hf ts off symCodes := by
  simp only [meterTextSelect, pickTable_eq, TextSegment.selectTables, SelectorMeter.done]
  rfl

/-- The selector runs before SBSYMCODES parsing. Install the real symbol table
only after its guarded parser has established the 31-bit prefix bound. -/
def SelectedText (L : Limits) (tb : Text.HuffTables) : Prop :=
  ∀ sc, FastBound sc L.maxSymbolsTotal 31 0 → TextTables L {tb with symCodes := sc}

theorem ReferredInputs.textSelect (h : ReferredInputs L rs) (hf : TextHuffFlags)
    (off : Nat) (symCodes : FastTable) :
    SelectionBound L 8 (SelectedText L) (meterTextSelect hf (Referred.tables rs) off symCodes) := by
  unfold meterTextSelect
  apply SelectionBound.pick h.tables
  intro _ _ fs
  apply SelectionBound.pick h.tables
  intro _ _ ds
  apply SelectionBound.pick h.tables
  intro _ _ dt
  apply SelectionBound.pick h.tables
  intro _ _ rdw
  apply SelectionBound.pick h.tables
  intro _ _ rdh
  apply SelectionBound.pick h.tables
  intro _ _ rdx
  apply SelectionBound.pick h.tables
  intro _ _ rdy
  apply SelectionBound.pick h.tables
  intro _ _ rsize
  apply SelectionBound.done
  intro sc bound
  exact ⟨fs,ds,dt,rdw,rdh,rdx,rdy,rsize,bound.weaken (Nat.le_refl _) (by decide) (Nat.le_refl _)⟩

/-- Shared prefix of the two segment wrappers. A rejected count incurs no
symbol append work. The check itself costs one dispatch. -/
def meterReferred (L : Limits) (rs : List Referred) (stage : Stage) (off : Nat) :
    Nat × Except Error (Array Bitmap) :=
  let count := referredCount rs
  match L.check .symbolsTotal count.2 stage off with
  | .error e => (count.1 + 1, .error e)
  | .ok () =>
    let m := referredSymbols rs
    (count.1 + 1 + m.1, .ok m.2)

theorem meterReferred_eq (L : Limits) (rs : List Referred) (stage : Stage) (off : Nat) :
    (meterReferred L rs stage off).2 =
      (do L.check .symbolsTotal (numSymbols rs) stage off
          pure (symbols rs)) := by
  simp only [meterReferred, referredCount_eq, (referredSymbols_eq rs).1]
  cases L.check .symbolsTotal (numSymbols rs) stage off <;> rfl

def referredBudget (L : Limits) : Nat := 2 * L.maxReferredSegments + 1 + gatherBudget L

theorem ReferredInputs.meter (h : ReferredInputs L rs) (stage : Stage) (off : Nat) :
    let m := meterReferred L rs stage off
    m.1 ≤ referredBudget L ∧
    (∀ e, L.check .symbolsTotal (numSymbols rs) stage off = .error e →
      m = ((referredCount rs).1 + 1, .error e)) ∧
    ∀ a, m.2 = .ok a → L.check .symbolsTotal (numSymbols rs) stage off = .ok () ∧
      a = symbols rs ∧ a.size = numSymbols rs ∧ a.size ≤ L.maxSymbolsTotal ∧
      ∀ b ∈ a, Fits L b := by
  have count := h.count_bounds.1
  simp only [meterReferred, referredCount_eq, referredBudget]
  cases check : L.check .symbolsTotal (numSymbols rs) stage off with
  | error =>
    exact ⟨by dsimp only; omega, (fun _ e => by cases e; rfl), fun _ e => by cases e⟩
  | ok =>
    obtain ⟨work, size, fits⟩ := h.gather check
    rw [(referredSymbols_eq rs).1]
    refine ⟨by dsimp only; omega, (fun _ e => by cases e), ?_⟩
    intro a e
    cases e
    exact ⟨rfl, rfl, (referredSymbols_eq rs).2, size, fits⟩

end JBIG2.Resources
