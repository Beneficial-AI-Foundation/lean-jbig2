import JBIG2Spec.Resources.Store
import JBIG2Spec.Resources.Page

/-!
# Open-page buffer accounting

The decoder charges emitted and open bytes against the decoded-byte cap.
A retained insertion additionally checks live results and open bytes
against the retained-byte cap at insertion time. The counters may overcount
after a duplicate open. Replacement and removal debit the actual old value.
Map work counts logical lookups, inserts and erases.
-/

namespace JBIG2.Resources

open Control

def openBytes (op : OpenPage) : Nat := op.state.bitmap.data.size

def bufferBytes (st : State) : Nat := mapSum openBytes st.opened

/-- The count includes already emitted pages. A successful close makes
room for exactly one emission without increasing the bound. -/
structure BufferShape (L : Limits) (n : Nat) (st : State) : Prop where
  sum : bufferBytes st ≤ st.buffered
  size : st.pages.size + st.opened.size ≤ n
  valid : ∀ (p : Nat) (op : OpenPage), st.opened[p]? = some op →
    op.number = p ∧ PageInv L op.state

structure BufferInv (L : Limits) (n : Nat) (st : State) : Prop extends BufferShape L n st where
  total : st.decoded + st.buffered ≤ L.maxDecodedBytes

variable {L : Limits} {n i p o : Nat} {st t : State} {ps : PageState} {op : OpenPage}

theorem buffer_empty (L : Limits) : BufferInv L 0 {} := by
  refine ⟨⟨Nat.le_of_eq (mapSum_empty openBytes), ?_, ?_⟩, Nat.zero_le _⟩ <;> simp

theorem BufferInv.weaken (h : BufferInv L n st) {m : Nat} (le : n ≤ m) : BufferInv L m st :=
  ⟨⟨h.sum,Nat.le_trans h.size le,h.valid⟩, h.total⟩

theorem BufferInv.actual (h : BufferInv L n st) :
    st.decoded + bufferBytes st ≤ L.maxDecodedBytes :=
  Nat.le_trans (Nat.add_le_add_left h.sum _) h.total

/-- Disjoint charges on the two classes of live buffers give a global
bound without requiring a retained insertion after the last page growth. -/
theorem BufferInv.live (h : BufferInv L n st) {P : Stored → Prop} {k : Nat}
    (store : StoreInv L P k st) :
    storeBytes st + bufferBytes st + st.decoded ≤ L.maxRetainedBytes + L.maxDecodedBytes := by
  have := h.actual
  have := store.sum
  have := store.retained
  omega

theorem BufferInv.openPage (h : BufferInv L n st) {node : Node}
    (ok : Control.openPage st node = .ok ps) : PageInv L ps := by
  simp only [Control.openPage,State.page?] at ok
  cases get : st.opened.get? (pageOf node) with
  | none => rw [get] at ok; cases ok
  | some op =>
    rw [get] at ok
    cases ok
    exact (h.valid _ op get).2

theorem BufferShape.openNew (h : BufferShape L n st) (valid : PageInv L ps) (p i : Nat) :
    BufferShape L (n+1) (st.openNew p i ps) := by
  refine ⟨Nat.le_trans (mapSum_insert_le openBytes st.opened p ⟨p,i,ps⟩)
    (Nat.add_le_add_right h.sum _), ?_, ?_⟩
  · have sz := h.size
    have le : (st.openNew p i ps).opened.size ≤ st.opened.size + 1 :=
      Std.HashMap.size_insert_le
    change st.pages.size + _ ≤ _
    omega
  · intro q op get
    simp only [State.openNew,Std.HashMap.getElem?_insert] at get
    split at get
    · rename_i eq
      cases get
      exact ⟨eq_of_beq eq,valid⟩
    · exact h.valid _ _ get

theorem BufferInv.openNew (h : BufferInv L n st) (valid : PageInv L ps)
    (guarded : st.decoded + st.buffered + ps.bitmap.data.size ≤ L.maxDecodedBytes)
    (p i : Nat) : BufferInv L (n+1) (st.openNew p i ps) :=
  ⟨h.toBufferShape.openNew valid p i, by simpa [State.openNew,Nat.add_assoc] using guarded⟩

/-- A replaced entry's actual size fits the counter before subtraction. -/
theorem BufferShape.debit (h : BufferShape L n st) (get : st.opened[p]? = some op) :
    openBytes op + mapSum openBytes (st.opened.erase p) ≤ st.buffered := by
  rw [← mapSum_erase openBytes get]
  exact h.sum

theorem BufferShape.setPage (h : BufferShape L n st) (valid : PageInv L ps) (p : Nat) :
    BufferShape L n (st.setPage p ps) := by
  unfold State.setPage
  split
  · rename_i op get
    have mem : p ∈ st.opened := Std.HashMap.mem_iff_isSome_getElem?.mpr
      (Option.isSome_of_eq_some get)
    obtain ⟨number,_⟩ := h.valid _ op get
    refine ⟨?_, ?_, ?_⟩
    · have debit := h.debit get
      change mapSum openBytes (st.opened.insert p {op with state := ps}) ≤
        st.buffered - openBytes op + ps.bitmap.data.size
      rw [mapSum_insert]
      change ps.bitmap.data.size + _ ≤ _
      omega
    · simp only [Std.HashMap.size_insert,mem,↓reduceIte]
      exact h.size
    · intro q a eq
      simp only [Std.HashMap.getElem?_insert] at eq
      split at eq
      · rename_i e
        cases eq
        exact ⟨number.trans (eq_of_beq e),valid⟩
      · exact h.valid _ _ eq
  · exact h

/-- On a hit, replacement of a growing page adds exactly its new rows.
On a miss the decoder keeps the state unchanged. -/
theorem BufferShape.growth (h : BufferShape L n st) (get : st.opened[p]? = some op)
    {bytes : Nat} (change : PageUpdate L op.state ps bytes) :
    (st.setPage p ps).buffered = st.buffered + bytes := by
  have lookup : st.opened.get? p = some op := get
  have debit := h.debit get
  unfold openBytes at debit
  simp only [State.setPage,lookup,change.size]
  omega

/-- A close debits exactly the buffer that can now be emitted. -/
structure BufferClose (L : Limits) (n : Nat) (st : State) (op : OpenPage) (t : State) : Prop where
  inv : BufferInv L n t
  page : PageInv L op.state
  size : t.opened.size + 1 = st.opened.size
  buffered : t.buffered + openBytes op = st.buffered
  actual : bufferBytes t + openBytes op = bufferBytes st
  room : t.pages.size + 1 + t.opened.size ≤ n
  available : t.decoded + t.buffered + openBytes op ≤ L.maxDecodedBytes
  store : t.store = st.store
  retained : t.retained = st.retained
  pages : t.pages = st.pages
  decoded : t.decoded = st.decoded

theorem BufferInv.close (h : BufferInv L n st) (ok : st.close p = some (op,t)) :
    op.number = p ∧ BufferClose L n st op t := by
  unfold State.close at ok
  cases get : st.opened.get? p with
  | none => rw [get] at ok; cases ok
  | some a =>
    rw [get] at ok
    cases ok
    obtain ⟨key,valid⟩ := h.valid _ _ get
    have lookup : st.opened[p]? = some op := get
    have mem : p ∈ st.opened := Std.HashMap.mem_iff_isSome_getElem?.mpr
      (Option.isSome_of_eq_some lookup)
    have count : (st.opened.erase p).size + 1 = st.opened.size := by
      rw [Std.HashMap.size_erase, ite_eq_left mem]
      have pos := List.length_pos_of_mem (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr lookup)
      rw [Std.HashMap.length_toList] at pos
      omega
    have total := h.total
    have sz := h.size
    have debit := h.toBufferShape.debit lookup
    have eq : bufferBytes st = openBytes op + mapSum openBytes (st.opened.erase p) :=
      mapSum_erase openBytes lookup
    change op.state.bitmap.data.size + mapSum openBytes (st.opened.erase p) ≤ st.buffered at debit
    refine ⟨key, ⟨⟨?_,?_,?_⟩,?_⟩, valid, count, ?_, ?_, ?_, ?_, rfl,rfl,rfl,rfl⟩
    · change mapSum openBytes (st.opened.erase p) ≤ st.buffered - op.state.bitmap.data.size
      omega
    · dsimp only; omega
    · intro j b hb
      simp only [Std.HashMap.getElem?_erase] at hb
      split at hb
      · cases hb
      · exact h.valid _ _ hb
    · dsimp only; omega
    · dsimp only [openBytes]; omega
    · rw [eq]; exact Nat.add_comm ..
    · dsimp only; omega
    · dsimp only [openBytes]; omega

/-- A lookup followed by one insert or erase on a hit. -/
def bufferMapWork (st : State) (p : Nat) : Nat :=
  match st.opened.get? p with
  | none => 1
  | some _ => 2

theorem bufferMap_bound (st : State) (p : Nat) :
    bufferMapWork st p ≤ 2 ∧
    (st.close p = none → bufferMapWork st p = 1) ∧
    (∀ op t, st.close p = some (op,t) → bufferMapWork st p = 2) ∧
    (∀ ps, st.opened.get? p = none → st.setPage p ps = st) := by
  unfold bufferMapWork State.close State.setPage
  cases st.opened.get? p <;> simp

/-- The replacement happens before the guard. Charge the map work on
either outcome, plus one dispatch for the decoded-byte check. -/
def meterUpdatePage (L : Limits) (st : State) (node : Node) (ps : PageState) (o : Nat) :
    Nat × Except Error State :=
  let p := pageOf node
  let t := st.setPage p ps
  (bufferMapWork st p + 1,
    match L.check .decodedBytes (t.decoded + t.buffered) .page o with
    | .error e => .error e
    | .ok () => .ok t)

theorem meterUpdatePage_eq (L : Limits) (st : State) (node : Node) (ps : PageState) (o : Nat) :
    let m := meterUpdatePage L st node ps o
    m.2 = updatePage L st node ps o ∧ m.1 ≤ 3 := by
  refine ⟨?_, Nat.succ_le_succ (bufferMap_bound ..).1⟩
  simp only [meterUpdatePage, updatePage, bind, Except.bind, pure, Except.pure]
  split <;> rename_i eq <;> rw [eq] <;> rfl

theorem updatePage_error (L : Limits) (st : State) (node : Node) (ps : PageState) (o : Nat)
    (e : Error) :
    let t := st.setPage (pageOf node) ps
    updatePage L st node ps o = .error e ↔
      L.maxDecodedBytes < t.decoded + t.buffered ∧
      e = .limitExceeded .decodedBytes .page o (t.decoded + t.buffered) L.maxDecodedBytes := by
  let t := st.setPage (pageOf node) ps
  change _ ↔ L.maxDecodedBytes < t.decoded + t.buffered ∧ _
  rw [← (meterUpdatePage_eq ..).1]
  cases hc : L.check .decodedBytes (t.decoded + t.buffered) .page o with
  | error err =>
    obtain ⟨eq,lt⟩ := Limits.check_error hc
    change L.maxDecodedBytes < _ at lt
    simp only [meterUpdatePage,← show t = st.setPage (pageOf node) ps from rfl,hc]
    simp [eq,lt,Limits.get,eq_comm]
  | ok =>
    have le : t.decoded + t.buffered ≤ L.maxDecodedBytes := (L.check_ok_iff ..).mp hc
    simp only [meterUpdatePage,← show t = st.setPage (pageOf node) ps from rfl,hc]
    simp [Nat.not_lt_of_le le]

theorem BufferShape.updatePage (h : BufferShape L n st) (valid : PageInv L ps) {node : Node}
    (ok : Control.updatePage L st node ps o = .ok t) :
    BufferInv L n t ∧ t = st.setPage (pageOf node) ps ∧ t.store = st.store ∧
      t.retained = st.retained ∧ t.decoded = st.decoded ∧ t.pages = st.pages := by
  rw [← (meterUpdatePage_eq ..).1] at ok
  simp only [meterUpdatePage] at ok
  split at ok
  · cases ok
  rename_i guard
  cases ok
  refine ⟨⟨h.setPage valid _,(L.check_ok_iff ..).mp guard⟩,rfl,?_⟩
  unfold State.setPage
  split <;> exact ⟨rfl,rfl,rfl,rfl⟩

/-- The page-information branch after parsing. A page with unknown height
starts with no rows, so the decoder skips the known-height check. -/
def openBuffer (L : Limits) (st : State) (p i : Nat) (pi : PageInfo) (o : Nat) :
    Except Error State := do
  if pi.height ≠ unknownPageHeight then
    L.check .decodedBytes (st.decoded + st.buffered + packedBytes pi.width pi.height) .page o
  let ps ← PageState.new L pi o
  pure (st.openNew p i ps)

def openBufferGuard (L : Limits) (st : State) (pi : PageInfo) (o : Nat) : Except Error Unit :=
  if pi.height ≠ unknownPageHeight then
    L.check .decodedBytes (st.decoded + st.buffered + packedBytes pi.width pi.height) .page o
  else .ok ()

def meterOpenBuffer (L : Limits) (st : State) (p i : Nat) (pi : PageInfo) (o : Nat) :
    PageMeter State :=
  match openBufferGuard L st pi o with
  | .error e => ⟨.error e,1,0⟩
  | .ok () =>
    let m := meterPageNew L pi o
    match m.out with
    | .error e => ⟨.error e,1 + m.work,m.bytes⟩
    | .ok ps => ⟨.ok (st.openNew p i ps),1 + m.work + 1,m.bytes⟩

theorem meterOpenBuffer_eq (L : Limits) (st : State) (p i : Nat) (pi : PageInfo) (o : Nat) :
    (meterOpenBuffer L st p i pi o).out = openBuffer L st p i pi o := by
  simp only [meterOpenBuffer, openBufferGuard, meterPageNew, meterPageBuffer,
    openBuffer, bind, Except.bind, pure, Except.pure]
  by_cases h : pi.height = unknownPageHeight <;> simp only [ne_eq,h,not_true_eq_false,
    not_false_eq_true,↓reduceIte]
  · cases PageState.new L pi o <;> rfl
  · cases L.check .decodedBytes (st.decoded + st.buffered + packedBytes pi.width pi.height)
      .page o <;> cases PageState.new L pi o <;> rfl

theorem openBuffer_excess {pi : PageInfo} (known : pi.height ≠ unknownPageHeight)
    (over : L.maxDecodedBytes < st.decoded + st.buffered + packedBytes pi.width pi.height)
    (p i o : Nat) :
    meterOpenBuffer L st p i pi o = ⟨.error (.limitExceeded .decodedBytes .page o
      (st.decoded + st.buffered + packedBytes pi.width pi.height) L.maxDecodedBytes),1,0⟩ := by
  have err := (L.check_eq_error_iff .decodedBytes
    (st.decoded + st.buffered + packedBytes pi.width pi.height) .page o).mpr over
  simp only [meterOpenBuffer, openBufferGuard, ite_eq_left known,err]
  rfl

theorem BufferInv.openGuard (h : BufferInv L n st) {pi : PageInfo}
    (guard : openBufferGuard L st pi o = .ok ()) (ok : PageState.new L pi o = .ok ps)
    (p i : Nat) :
    BufferInv L (n+1) (st.openNew p i ps) := by
  obtain ⟨eq,_,_,post⟩ := pageNew_bound L pi o
  rw [eq,ok] at post
  obtain ⟨valid,info,_,height,_⟩ := post
  apply h.openNew valid
  rw [ps.bitmap.size_eq,valid.width,info,height]
  by_cases known : pi.height = unknownPageHeight
  · simpa [known] using h.total
  · simp only [openBufferGuard,known,ne_eq,not_false_eq_true,↓reduceIte] at guard
    rw [ite_eq_right known]
    exact (L.check_ok_iff ..).mp guard

theorem BufferInv.openBuffer (h : BufferInv L n st) (p i : Nat) (pi : PageInfo) (o : Nat) :
    let m := meterOpenBuffer L st p i pi o
    m.work ≤ 3 + maxPacked L ∧ m.bytes ≤ maxPacked L ∧
    (∀ e, m.out = .error e → m.bytes = 0) ∧
    ∀ t, m.out = .ok t → BufferInv L (n+1) t ∧
      t.buffered = st.buffered + m.bytes ∧ t.store = st.store ∧ t.retained = st.retained ∧
      t.decoded = st.decoded ∧ t.pages = st.pages := by
  simp only [meterOpenBuffer]
  split
  · exact ⟨by dsimp only; omega,Nat.zero_le _,(fun _ _ => rfl),fun _ e => by cases e⟩
  rename_i guard
  obtain ⟨eq,work,bytes,post⟩ := pageNew_bound L pi o
  split
  · rename_i err
    rw [err] at post
    exact ⟨by dsimp only; omega,bytes,(fun _ _ => post.1),fun _ e => by cases e⟩
  · rename_i state ok
    refine ⟨by dsimp only; omega,bytes,(fun _ e => by cases e),?_⟩
    intro t e
    cases e
    have hn := eq.symm.trans ok
    refine ⟨h.openGuard guard hn p i,?_,rfl,rfl,rfl,rfl⟩
    simp [State.openNew,meterPageNew,meterPageBuffer,hn]

/-- A retained-byte check on the proposed total is sufficient for opening
a page, including a duplicate page number. -/
theorem openNew_combined
    (guard : L.check .retainedBytes (st.retained + st.buffered + ps.bitmap.data.size)
      .page o = .ok ()) (p i : Nat) :
    (st.openNew p i ps).retained + (st.openNew p i ps).buffered ≤ L.maxRetainedBytes := by
  have le : st.retained + st.buffered + ps.bitmap.data.size ≤ L.maxRetainedBytes :=
    (L.check_ok_iff ..).mp guard
  simpa [State.openNew,Nat.add_assoc] using le

theorem setPage_combined
    (guard : L.check .retainedBytes (st.retained + (st.setPage p ps).buffered)
      .page o = .ok ()) :
    (st.setPage p ps).retained + (st.setPage p ps).buffered ≤ L.maxRetainedBytes := by
  have ret : (st.setPage p ps).retained = st.retained := by
    unfold State.setPage
    split <;> rfl
  rw [ret]
  exact (L.check_ok_iff ..).mp guard

theorem BufferClose.combined (h : BufferClose L n st op t)
    (le : st.retained + st.buffered ≤ L.maxRetainedBytes) :
    t.retained + t.buffered ≤ L.maxRetainedBytes := by
  rw [h.retained]
  have := h.buffered
  omega

theorem BufferShape.combined (h : BufferShape L n st) {P : Stored → Prop} {k : Nat}
    (store : StoreInv L P k st) (le : st.retained + st.buffered ≤ L.maxRetainedBytes) :
    storeBytes st + bufferBytes st ≤ L.maxRetainedBytes :=
  Nat.le_trans (Nat.add_le_add store.sum h.sum) le

end JBIG2.Resources
