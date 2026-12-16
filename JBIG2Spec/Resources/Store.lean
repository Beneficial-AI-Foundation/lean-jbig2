import JBIG2.Decode
import JBIG2Spec.Resources.GraphStep

/-!
# Retained result accounting

Sum the actual map entries, independently of bucket order. Charge map
queries and updates as logical operations, fold and filter per entry,
retention flags per visited list cell, and each evaluation of Stored.bytes
for dispatch and any bitmap array it traverses. Insertions check the full
pre-release total, including the page buffers, before replacing an entry.
-/

namespace JBIG2.Resources

open Std (HashMap)
open Control

variable {α : Type} {m : HashMap Nat α} {k : Nat} {v : α}

/-- A sum over all live values, counting a shared value once per key. -/
def mapSum (f : α → Nat) (m : HashMap Nat α) : Nat :=
  (m.toList.map (fun x => f x.2)).sum

theorem mapSum_empty (f : α → Nat) : mapSum f ∅ = 0 := by
  simp [mapSum]

private theorem perm_sum {xs ys : List α} (p : xs.Perm ys) (f : α → Nat) :
    (xs.map f).sum = (ys.map f).sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.map_cons,List.sum_cons]; omega
  | trans _ _ a b => exact a.trans b

theorem mapSum_insert (f : α → Nat) (m : HashMap Nat α) (k : Nat) (v : α) :
    mapSum f (m.insert k v) = f v + mapSum f (m.erase k) := by
  have eq : (m.erase k).Equiv (m.filter fun i _ => !(k == i)) := by
    apply Std.HashMap.Equiv.of_forall_getElem?_eq
    intro i
    rw [Std.HashMap.getElem?_erase,Std.HashMap.getElem?_filter']
    cases m[i]? <;> cases (k == i) <;> rfl
  have perm : (m.insert k v).toList.Perm ((k,v) :: (m.erase k).toList) := by
    apply Std.HashMap.toList_insert_perm.trans
    apply List.Perm.cons
    exact (eq.toList_perm.trans Std.HashMap.toList_filter).symm
  unfold mapSum
  rw [perm_sum perm (fun x => f x.2)]
  rfl

theorem mapSum_erase (f : α → Nat) (get : m[k]? = some v) :
    mapSum f m = f v + mapSum f (m.erase k) := by
  have eq : m.Equiv (m.insert k v) := by
    apply Std.HashMap.Equiv.of_forall_getElem?_eq
    intro i
    by_cases h : k = i
    · subst i; simpa using get
    · simp [Std.HashMap.getElem?_insert,h]
  rw [← mapSum_insert]
  exact (perm_sum eq.toList_perm (fun x => f x.2))

theorem mapSum_insert_le (f : α → Nat) (m : HashMap Nat α) (k : Nat) (v : α) :
    mapSum f (m.insert k v) ≤ mapSum f m + f v := by
  rw [mapSum_insert, Nat.add_comm]
  apply Nat.add_le_add_right
  cases get : m[k]? with
  | some old => have := mapSum_erase f get; omega
  | none =>
    have eq : (m.erase k).Equiv m := by
      apply Std.HashMap.Equiv.of_forall_getElem?_eq
      intro i
      by_cases h : k = i
      · subst i; simp [get]
      · simp [Std.HashMap.getElem?_erase,h]
    exact Nat.le_of_eq (perm_sum eq.toList_perm (fun x => f x.2))

/-- Filtering and summing discarded entries partitions the original sum,
even when the filter changes iteration order. -/
theorem mapSum_filter (f : α → Nat) (m : HashMap Nat α) (drop : α → Bool) :
    mapSum f m = mapSum f (m.filter (fun _ x => !drop x)) +
      m.fold (fun n _ x => if drop x then n + f x else n) 0 := by
  have aux (l : List (Nat × α)) (n : Nat) :
      (l.map (fun x => f x.2)).sum + n =
      ((l.filter (fun x => !drop x.2)).map (fun x => f x.2)).sum +
        l.foldl (fun n x => if drop x.2 then n + f x.2 else n) n := by
    induction l generalizing n with
    | nil => simp
    | cons x xs ih =>
      cases h : drop x.2
      · simp [h, Nat.add_assoc, ih]
      · have := ih (n + f x.2)
        simp only [List.map_cons,List.sum_cons,List.filter_cons,h,Bool.not_true,
          Bool.false_eq_true,↓reduceIte,List.foldl_cons]
        omega
  rw [Std.HashMap.fold_eq_foldl_toList]
  unfold mapSum
  rw [perm_sum (Std.HashMap.toList_filter (m := m) (f := fun _ x => !drop x)) (fun x => f x.2)]
  exact aux m.toList 0

def storeBytes (st : State) : Nat := mapSum (fun e => e.2.bytes) st.store

/-- The store size is bounded by the number of nodes already processed.
P records the resource properties of each retained result. -/
structure StoreInv (L : Limits) (P : Stored → Prop) (n : Nat) (st : State) : Prop where
  sum : storeBytes st ≤ st.retained
  retained : st.retained ≤ L.maxRetainedBytes
  size : st.store.size ≤ n
  valid : ∀ (j q : Nat) (s : Stored), st.store[j]? = some (q,s) → P s

variable {L : Limits} {P : Stored → Prop} {n : Nat} {st t : State}

/-- Release transitions leave all page state intact. -/
structure StoreDrop (st t : State) : Prop where
  opened : t.opened = st.opened
  buffered : t.buffered = st.buffered
  pages : t.pages = st.pages
  decoded : t.decoded = st.decoded
  size : t.store.size ≤ st.store.size
  retained : t.retained ≤ st.retained
  sum : storeBytes t ≤ storeBytes st
  valid : ∀ (j : Nat) (v : Nat × Stored), t.store[j]? = some v → st.store[j]? = some v
  debit : t.retained = st.retained - (storeBytes st - storeBytes t)

theorem StoreDrop.refl (st : State) : StoreDrop st st :=
  ⟨rfl,rfl,rfl,rfl,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,fun _ _ h => h,by simp⟩

theorem StoreDrop.trans {u : State} (a : StoreDrop st t) (b : StoreDrop t u) :
    StoreDrop st u :=
  ⟨b.opened.trans a.opened,b.buffered.trans a.buffered,b.pages.trans a.pages,
    b.decoded.trans a.decoded,Nat.le_trans b.size a.size,Nat.le_trans b.retained a.retained,
    Nat.le_trans b.sum a.sum,fun j v h => a.valid j v (b.valid j v h),by
      have := a.debit
      have := b.debit
      have := a.sum
      have := b.sum
      omega⟩

theorem StoreDrop.combined (d : StoreDrop st t)
    (ok : st.retained + st.buffered ≤ L.maxRetainedBytes) :
    t.retained + t.buffered ≤ L.maxRetainedBytes := by
  rw [d.buffered]
  exact Nat.le_trans (Nat.add_le_add_right d.retained _) ok

theorem store_empty (L : Limits) (P : Stored → Prop) : StoreInv L P 0 {} := by
  constructor
  · exact Nat.le_of_eq (mapSum_empty _)
  · exact Nat.zero_le _
  · exact Nat.le_of_eq Std.HashMap.size_empty
  · simp

theorem StoreInv.weaken (h : StoreInv L P n st) {m : Nat} (le : n ≤ m) :
    StoreInv L P m st :=
  ⟨h.sum,h.retained,Nat.le_trans h.size le,h.valid⟩

theorem StoreInv.drop (h : StoreInv L P n st) (d : StoreDrop st t) : StoreInv L P n t := by
  refine ⟨?_,Nat.le_trans d.retained h.retained,Nat.le_trans d.size h.size,
    fun j q s get => h.valid j q s (d.valid j _ get)⟩
  have := d.debit
  have := h.sum
  have := d.sum
  omega

theorem store_release (st : State) (j : Nat) : StoreDrop st (st.release j) := by
  unfold State.release
  split
  · rename_i q s get
    have eq : storeBytes st = s.bytes + mapSum (fun x : Nat × Stored => x.2.bytes)
        (st.store.erase j) := mapSum_erase (fun x : Nat × Stored => x.2.bytes) get
    refine ⟨rfl,rfl,rfl,rfl,Std.HashMap.size_erase_le,Nat.sub_le ..,?_,?_,?_⟩
    · rw [eq]
      exact Nat.le_add_left ..
    · intro k v hv
      simp only [Std.HashMap.getElem?_erase] at hv
      split at hv
      · cases hv
      · exact hv
    · rw [eq,storeBytes]
      simp
  · exact .refl _

theorem store_releasePage (st : State) (p : Nat) : StoreDrop st (st.releasePage p) := by
  let gone := st.store.fold (fun n _ (q,s) => if q == p then n + s.bytes else n) 0
  have eq : storeBytes st = storeBytes (st.releasePage p) + gone :=
    mapSum_filter (fun x : Nat × Stored => x.2.bytes) st.store (fun x => x.1 == p)
  refine ⟨rfl,rfl,rfl,rfl,Std.HashMap.size_filter_le_size,Nat.sub_le ..,by omega,?_,?_⟩
  · intro k v get
    simp only [State.releasePage,Std.HashMap.getElem?_filter'] at get
    exact (Option.filter_eq_some_iff.mp get).1
  · change st.retained - gone = _
    omega

/-- Each bitmap array is folded in full by the corresponding byte count. -/
def storedWork : Stored → Nat
  | .dict d => 1 + d.symbols.size
  | .patterns d => 1 + d.patterns.size
  | _ => 1

def storedBudget (L : Limits) := 1 + max L.maxSymbolsTotal L.maxPatterns

def StoreCosts (L : Limits) (P : Stored → Prop) : Prop :=
  ∀ x, P x → storedWork x ≤ storedBudget L

/-- One lookup. A hit also erases the entry and evaluates its byte count. -/
def releaseWork (st : State) (j : Nat) : Nat :=
  match st.store.get? j with
  | none => 1
  | some (_,s) => 2 + storedWork s

theorem StoreInv.releaseWork (h : StoreInv L P n st) (cost : StoreCosts L P) (j : Nat) :
    Resources.releaseWork st j ≤ 2 + storedBudget L := by
  unfold Resources.releaseWork
  split
  · omega
  · rename_i q s get
    exact Nat.add_le_add_left (cost s (h.valid j q s get)) _

/-- One fold visit and one filter test per entry. Only removed entries
have their byte counts evaluated. -/
def releasePageWork (st : State) (p : Nat) : Nat :=
  1 + st.store.fold (fun n _ (q,s) => n + 2 + (if q == p then storedWork s else 0)) 0

theorem StoreInv.releasePageWork (h : StoreInv L P n st) (cost : StoreCosts L P) (p : Nat) :
    Resources.releasePageWork st p ≤ 1 + n * (2 + storedBudget L) := by
  rw [Resources.releasePageWork,Std.HashMap.fold_eq_foldl_toList]
  apply Nat.add_le_add_left
  have aux (xs : List (Nat × Nat × Stored)) (acc : Nat)
      (mem : ∀ x ∈ xs, x ∈ st.store.toList) :
      xs.foldl (fun a x => a + 2 + (if x.2.1 == p then storedWork x.2.2 else 0)) acc ≤
        acc + xs.length * (2 + storedBudget L) := by
    induction xs generalizing acc with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨j,q,s⟩ := x
      have cap := cost s (h.valid j q s (Std.HashMap.mem_toList_iff_getElem?_eq_some.mp
        (mem _ (by simp))))
      rw [List.foldl_cons,List.length_cons,Nat.succ_mul]
      refine Nat.le_trans (ih _ (fun x hx => mem x (List.mem_cons_of_mem _ hx))) ?_
      dsimp only
      split <;> omega
  have bound := aux st.store.toList 0 (fun _ hx => hx)
  rw [Std.HashMap.length_toList,Nat.zero_add] at bound
  exact Nat.le_trans bound (Nat.mul_le_mul_right _ h.size)

/-- Charge the zip and fold visits, the individual retention lookup and
only the releases actually taken. Repeated targets see the updated map. -/
def releaseRefsLoop (hd : SegmentHeader) : List Nat → Nat → State → Nat × State
  | [], _, st => (0,st)
  | j :: js, k, st =>
    let bit := retentionAt hd.retention (k+1)
    let r := if bit.1 then (0,st) else (releaseWork st j, st.release j)
    let m := releaseRefsLoop hd js (k+1) r.2
    (2 + bit.2 + r.1 + m.1, m.2)

private theorem bitCost (bs : List Bool) (i : Nat) :
    (retentionAt bs i).1 = bs.getD i false ∧ (retentionAt bs i).2 ≤ i+1 := by
  induction bs generalizing i with
  | nil => simp [retentionAt]
  | cons b bs ih =>
    cases i with
    | zero => simp [retentionAt]
    | succ i =>
      obtain ⟨eq,le⟩ := ih i
      simp only [retentionAt,List.getD_cons_succ,eq,true_and]
      omega

theorem releaseRefsLoop_eq (hd : SegmentHeader) (js : List Nat) (k : Nat) (st : State) :
    (releaseRefsLoop hd js k st).2 =
      (js.zipIdx k).foldl
        (fun t (j, i) => if hd.retainsReferred i then t else t.release j) st ∧
    StoreDrop st (releaseRefsLoop hd js k st).2 := by
  induction js generalizing k st with
  | nil => exact ⟨rfl,.refl _⟩
  | cons j js ih =>
    simp only [releaseRefsLoop,List.zipIdx_cons,List.foldl_cons,(bitCost ..).1,
      SegmentHeader.retainsReferred] at ih ⊢
    split <;> rename_i bit <;> simp only [bit, ↓reduceIte]
    · exact ih _ _
    · exact ⟨(ih _ _).1,(store_release st j).trans (ih _ _).2⟩

theorem releaseRefsLoop_bound (h : StoreInv L P n st) (cost : StoreCosts L P)
    (hd : SegmentHeader) (js : List Nat) (k : Nat)
    (count : k + js.length ≤ L.maxReferredSegments) :
    (releaseRefsLoop hd js k st).1 ≤ js.length * (5 + L.maxReferredSegments + storedBudget L) := by
  induction js generalizing k st with
  | nil => simp [releaseRefsLoop]
  | cons j js ih =>
    rw [List.length_cons] at count
    have bit := (bitCost hd.retention (k+1)).2
    have bound := h.releaseWork cost j
    simp only [releaseRefsLoop,List.length_cons,Nat.succ_mul]
    split
    · have := ih h (k+1) (by omega)
      dsimp only
      omega
    · have := ih (h.drop (store_release st j)) (k+1) (by omega)
      dsimp only
      omega

def meterReleaseReferred (opt : DecodeOptions) (st : State) (node : Node) : Nat × State :=
  if opt.graph.deadRefs then (1,st) else
    let m := releaseRefsLoop node.seg.header node.refs 0 st
    (1 + m.1,m.2)

def releaseRefsBudget (L : Limits) : Nat :=
  1 + L.maxReferredSegments * (5 + L.maxReferredSegments + storedBudget L)

theorem meterReleaseReferred_eq (opt : DecodeOptions) (st : State) (node : Node) :
    (meterReleaseReferred opt st node).2 = releaseReferred opt st node ∧
    StoreDrop st (releaseReferred opt st node) := by
  unfold meterReleaseReferred releaseReferred
  split
  · exact ⟨rfl,.refl _⟩
  · obtain ⟨eq,post⟩ := releaseRefsLoop_eq node.seg.header node.refs 0 st
    rw [eq] at post
    exact ⟨eq,post⟩

theorem StoreInv.releaseReferred (h : StoreInv L P n st) (cost : StoreCosts L P)
    (opt : DecodeOptions) {node : Node} (count : node.refs.length ≤ L.maxReferredSegments) :
    (meterReleaseReferred opt st node).1 ≤ releaseRefsBudget L ∧
    StoreInv L P n (Control.releaseReferred opt st node) := by
  refine ⟨?_, h.drop (meterReleaseReferred_eq opt st node).2⟩
  unfold meterReleaseReferred releaseRefsBudget
  split
  · exact Nat.le_add_right ..
  · exact Nat.add_le_add_left (Nat.le_trans
      (releaseRefsLoop_bound h cost _ _ 0 (by simpa using count))
      (Nat.mul_le_mul_right _ count)) _

/-- Charge both syntactic evaluations of the new byte count on acceptance,
one on rejection and none when the result is not retained. -/
def meterPut (L : Limits) (st : State) (i p : Nat) (s : Stored) (keep : Bool) (o : Nat) :
    Nat × Except Error State :=
  if !keep then (1,.ok st) else
  match L.check .retainedBytes (st.retained + s.bytes + st.buffered) .page o with
  | .error e => (2 + storedWork s,.error e)
  | .ok () =>
    let t := st.release i
    (3 + storedWork s + releaseWork st i + storedWork s,
      .ok {t with store := t.store.insert i (p,s),retained := t.retained + s.bytes})

theorem meterPut_eq (L : Limits) (st : State) (i p : Nat) (s : Stored) (keep : Bool) (o : Nat) :
    (meterPut L st i p s keep o).2 = st.put L i p s keep o := by
  cases keep <;> cases eq : L.check .retainedBytes (st.retained + s.bytes + st.buffered) .page o <;>
    simp [meterPut,State.put,eq,bind,Except.bind,pure,Except.pure]

def putBudget (L : Limits) : Nat := 5 + 3 * storedBudget L

theorem StoreInv.putWork (h : StoreInv L P n st) (cost : StoreCosts L P) (i p : Nat)
    {s : Stored} (valid : P s) (keep : Bool) (o : Nat) :
    (meterPut L st i p s keep o).1 ≤ putBudget L := by
  have := h.releaseWork cost i
  have := cost s valid
  unfold meterPut putBudget
  split
  · dsimp only; omega
  split <;> dsimp only <;> omega

theorem store_put_error (L : Limits) (st : State) (i p : Nat) (s : Stored) (keep : Bool)
    (o : Nat) (e : Error) :
    st.put L i p s keep o = .error e ↔ keep = true ∧
    L.maxRetainedBytes < st.retained + s.bytes + st.buffered ∧
    e = .limitExceeded .retainedBytes .page o (st.retained + s.bytes + st.buffered)
      L.maxRetainedBytes := by
  rw [← meterPut_eq]
  cases keep with
  | false => simp [meterPut]
  | true =>
    simp only [meterPut,Bool.not_true,Bool.false_eq_true,↓reduceIte,true_and]
    cases hc : L.check .retainedBytes (st.retained + s.bytes + st.buffered) .page o with
    | error err =>
      obtain ⟨eq,lt⟩ := Limits.check_error hc
      change L.maxRetainedBytes < _ at lt
      rw [eq]
      simp [lt,Limits.get,eq_comm]
    | ok =>
      have le : st.retained + s.bytes + st.buffered ≤ L.maxRetainedBytes :=
        (L.check_ok_iff ..).mp hc
      simp [Nat.not_lt_of_le le]

/-- A kept entry always fits the combined budget. A skipped entry
preserves it whenever the incoming state already satisfied it. -/
structure StorePut (L : Limits) (P : Stored → Prop) (n : Nat) (st t : State)
    (keep : Bool) : Prop where
  inv : StoreInv L P (n+1) t
  opened : t.opened = st.opened
  buffered : t.buffered = st.buffered
  pages : t.pages = st.pages
  decoded : t.decoded = st.decoded
  combined : keep = true ∨ st.retained + st.buffered ≤ L.maxRetainedBytes →
    t.retained + t.buffered ≤ L.maxRetainedBytes

theorem StoreInv.put (h : StoreInv L P n st) {i p o : Nat} {s : Stored} {keep : Bool}
    (valid : P s) (ok : st.put L i p s keep o = .ok t) : StorePut L P n st t keep := by
  rw [← meterPut_eq] at ok
  cases keep with
  | false =>
    cases ok
    exact ⟨h.weaken (Nat.le_succ _),rfl,rfl,rfl,rfl,by simp⟩
  | true =>
    simp only [meterPut,Bool.not_true,Bool.false_eq_true,↓reduceIte] at ok
    split at ok
    · cases ok
    rename_i guard
    cases ok
    have le : st.retained + s.bytes + st.buffered ≤ L.maxRetainedBytes :=
      (L.check_ok_iff ..).mp guard
    have d := store_release st i
    have old := h.drop d
    have total : (st.release i).retained + s.bytes + (st.release i).buffered ≤
        L.maxRetainedBytes := by
      rw [d.buffered]
      have := d.retained
      omega
    refine ⟨?_,d.opened,d.buffered,d.pages,d.decoded,fun _ => total⟩
    refine ⟨?_,Nat.le_trans (Nat.le_add_right _ _) total,
      Nat.le_trans Std.HashMap.size_insert_le (Nat.succ_le_succ old.size),?_⟩
    · exact Nat.le_trans (mapSum_insert_le (fun x : Nat × Stored => x.2.bytes)
        (st.release i).store i (p,s)) (Nat.add_le_add_right old.sum _)
    · intro j q b get
      simp only [Std.HashMap.getElem?_insert] at get
      split at get
      · cases get; exact valid
      · exact old.valid _ _ _ get

end JBIG2.Resources
