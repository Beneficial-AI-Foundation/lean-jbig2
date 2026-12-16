import JBIG2Spec.Resources.State
import JBIG2Spec.Resources.PageOrder

/-!
# Page emission costs

The single-page meter follows finish, the decoded-byte check, the array
push and release of retained page results. Slots include the full output
of each push to allow for copying. Packed bytes count only crop requests.
Explicit end-of-page includes the lookup and possible erase. At end of
input the ordered fold charges sorting before the first page attempt and
stops on the first error.
-/

namespace JBIG2.Resources

open Control

variable {L : Limits} {i p o : Nat} {st t : State} {op : OpenPage}

structure EmitMeter where
  out : Except Error State
  work : Nat
  slots : Nat
  bytes : Nat

def meterEmitPage (L : Limits) (st : State) (op : OpenPage) (o : Nat) : EmitMeter :=
  let f := meterPageFinish op.state o
  match f.out with
  | .error e => ⟨.error e,f.work,0,f.bytes⟩
  | .ok b =>
    let total := st.decoded + packedBytes b.width b.height
    match L.check .decodedBytes total .page o with
    | .error e => ⟨.error e,f.work+1,0,f.bytes⟩
    | .ok () =>
      let page : Page := ⟨op.number,op.state.info,b,op.state.defaultPixel⟩
      let next := {st with decoded := total, pages := st.pages.push page}
      ⟨.ok (next.releasePage op.number),
        f.work + 1 + next.pages.size + releasePageWork next op.number,next.pages.size,f.bytes⟩

theorem meterEmitPage_eq (L : Limits) (st : State) (op : OpenPage) (o : Nat) :
    (meterEmitPage L st op o).out = emitPage L st op o := by
  simp only [meterEmitPage,meterPageFinish_eq,emitPage,fast,bind,Except.bind,pure,Except.pure]
  cases op.state.finish o with
  | error => rfl
  | ok b =>
    dsimp only
    cases L.check .decodedBytes (st.decoded + packedBytes b.width b.height) .page o <;> rfl

def emitPageWork (L : Limits) (i : Nat) :=
  1 + maxPacked L + 1 + i + (1 + i * (2 + storedBudget L))

/-- Costs include the crop even on a failed byte check. For the raw work
bound the only capacity assumption is one slot in the page count. -/
theorem meterEmitPage_cost (h : StateInv L i st) (valid : PageInv L op.state)
    (room : st.pages.size + 1 ≤ i) (o : Nat) :
    let m := meterEmitPage L st op o
    m.work ≤ emitPageWork L i ∧ m.slots ≤ i ∧ m.bytes ≤ openBytes op := by
  obtain ⟨cost,_,post⟩ := pageFinish_bound valid o
  have rel := h.store.releasePageWork (stored_costs L) op.number
  simp only [meterEmitPage,emitPageWork]
  split
  · rename_i eq
    rw [eq] at post
    exact ⟨by dsimp only; omega, Nat.zero_le _, Nat.le_trans (Nat.le_of_eq post.1) (Nat.zero_le _)⟩
  · rename_i b eq
    rw [eq] at post
    obtain ⟨_,_,_,_,size,charged⟩ := post
    have bytes : (meterPageFinish op.state o).bytes ≤ openBytes op := by
      rw [charged]
      split
      · exact size
      · exact Nat.zero_le _
    split
    · exact ⟨by dsimp only; omega,Nat.zero_le _,bytes⟩
    · simp only [Array.size_push]
      exact ⟨Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right cost _) room) rel,room,bytes⟩

/-- The decoded check cannot fail once the pending buffer fits. Missing
final stripe is then the only possible production error. -/
theorem emitPage_error (valid : PageInv L op.state)
    (available : st.decoded + st.buffered + openBytes op ≤ L.maxDecodedBytes) (o : Nat)
    (e : Error) :
    emitPage L st op o = .error e ↔
      op.state.finalHeight = none ∧ e = .malformed .page o 0 6 := by
  rw [← meterEmitPage_eq]
  obtain ⟨_,_,post⟩ := pageFinish_bound valid o
  simp only [meterEmitPage]
  split
  · rename_i eq
    rw [eq] at post
    simp [post.2.1,post.2.2,eq_comm]
  · rename_i b eq
    rw [eq] at post
    obtain ⟨final,_,_,_,size,_⟩ := post
    have le : st.decoded + packedBytes b.width b.height ≤ L.maxDecodedBytes := by
      rw [b.size_eq] at size
      change packedBytes b.width b.height ≤ openBytes op at size
      omega
    have ok := (L.check_ok_iff .decodedBytes _ .page o).mpr le
    simp [ok,final]

def meterEndPage (L : Limits) (st : State) (p o : Nat) : EmitMeter :=
  let w := bufferMapWork st p
  match st.close p with
  | none => ⟨.ok st,w,0,0⟩
  | some (op,u) =>
    let m := meterEmitPage L u op o
    {m with work := w + m.work}

def endPageWork (L : Limits) (i : Nat) := 2 + emitPageWork L i

theorem meterEndPage_eq (L : Limits) (st : State) (p o : Nat) :
    (meterEndPage L st p o).out = endPage L st p o := by
  simp only [meterEndPage,meterEmitPage_eq,endPage]
  cases st.close p with
  | none => rfl
  | some pair => cases pair; rfl

/-- Closing and emitting transfers a page from the open set to the output.
A miss leaves both collections intact. -/
structure EndPagePost (L : Limits) (i : Nat) (st t : State) : Prop where
  inv : StateInv L i t
  count : t.pages.size + t.opened.size = st.pages.size + st.opened.size
  total : t.decoded + t.buffered ≤ st.decoded + st.buffered
  live : t.retained + t.buffered ≤ st.retained + st.buffered

theorem StateInv.endPage (h : StateInv L i st) (p o : Nat) :
    let m := meterEndPage L st p o
    m.work ≤ endPageWork L i ∧ m.slots ≤ i ∧ m.bytes ≤ maxPacked L ∧
    ∀ t, m.out = .ok t → EndPagePost L i st t := by
  have lookup := (bufferMap_bound st p).1
  simp only [meterEndPage,endPageWork]
  split
  · refine ⟨Nat.le_trans lookup (Nat.le_add_right ..), Nat.zero_le _, Nat.zero_le _, ?_⟩
    intro t ok
    cases ok
    exact ⟨h,rfl,Nat.le_refl _,Nat.le_refl _⟩
  · rename_i op u eq
    obtain ⟨hu,_,close⟩ := h.close eq
    have room := close.room
    obtain ⟨work,slots,bytes⟩ := meterEmitPage_cost hu close.page (by omega) o
    refine ⟨Nat.add_le_add lookup work,slots,Nat.le_trans bytes close.page.fits.bytes,?_⟩
    intro t ok
    have post := hu.emit close.page room close.available ((meterEmitPage_eq ..).symm.trans ok)
    refine ⟨post.inv,?_,?_,?_⟩
    · rw [post.count,post.opened,close.pages,← close.size]
      omega
    · rw [post.buffered,← close.buffered,← close.decoded]
      have := post.decoded
      omega
    · rw [post.buffered,← close.buffered,← close.retained]
      have := post.retained
      omega

/-- The fold obtains its argument list from the sorted array. Charge one
dispatch per attempted page and one at normal termination. -/
def meterEmitLoop (L : Limits) (o : Nat) : List OpenPage → State → EmitMeter
  | [], st => ⟨.ok st,1,0,0⟩
  | op :: ops, st =>
    let m := meterEmitPage L st op o
    match m.out with
    | .error e => ⟨.error e,1 + m.work,m.slots,m.bytes⟩
    | .ok u =>
      let r := meterEmitLoop L o ops u
      ⟨r.out,1 + m.work + r.work,m.slots + r.slots,m.bytes + r.bytes⟩

theorem meterEmitLoop_eq (L : Limits) (o : Nat) (ops : List OpenPage) (st : State) :
    (meterEmitLoop L o ops st).out =
      ops.foldlM (fun u op => emitPage L u op o) st := by
  induction ops generalizing st with
  | nil => rfl
  | cons op ops ih =>
    simp only [meterEmitLoop,meterEmitPage_eq,ih,List.foldlM_cons,bind,Except.bind]
    cases emitPage L st op o <;> rfl

structure EmitLoopPost (L : Limits) (i : Nat) (st : State) (ops : List OpenPage)
    (t : State) : Prop where
  inv : StateInv L i t
  count : t.pages.size = st.pages.size + ops.length
  opened : t.opened = st.opened
  buffered : t.buffered = st.buffered
  retained : t.retained ≤ st.retained
  decoded : t.decoded ≤ st.decoded + (ops.map openBytes).sum

/-- Reserve one output slot and the sum of pending buffers for every
remaining page. Finishing can consume less if a page is cropped. -/
theorem StateInv.emitLoop (h : StateInv L i st) (o : Nat) (ops : List OpenPage)
    (valid : ∀ op ∈ ops, PageInv L op.state)
    (room : st.pages.size + ops.length + st.opened.size ≤ i)
    (available : st.decoded + st.buffered + (ops.map openBytes).sum ≤ L.maxDecodedBytes) :
    let m := meterEmitLoop L o ops st
    m.work ≤ ops.length * (1 + emitPageWork L i) + 1 ∧ m.slots ≤ ops.length * i ∧
    m.bytes ≤ (ops.map openBytes).sum ∧
    ∀ t, m.out = .ok t → EmitLoopPost L i st ops t := by
  induction ops generalizing st with
  | nil =>
    refine ⟨by simp [meterEmitLoop], Nat.zero_le _, Nat.zero_le _, ?_⟩
    intro t ok
    cases ok
    exact ⟨h,rfl,rfl,rfl,Nat.le_refl _,Nat.le_refl _⟩
  | cons op ops ih =>
    have first := valid op (by simp)
    simp only [List.length_cons,List.map_cons,List.sum_cons] at room available
    obtain ⟨work,slots,bytes⟩ := meterEmitPage_cost h first (by omega) o
    simp only [meterEmitLoop,List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons]
    split
    · exact ⟨by dsimp only; omega,by dsimp only; omega,by dsimp only; omega,
        fun _ ok => by cases ok⟩
    · rename_i u eq
      have step := h.emit first (by omega) (by omega) ((meterEmitPage_eq ..).symm.trans eq)
      have rem : u.pages.size + ops.length + u.opened.size ≤ i := by
        rw [step.count,step.opened]; omega
      have cap : u.decoded + u.buffered + (ops.map openBytes).sum ≤ L.maxDecodedBytes := by
        rw [step.buffered]
        have := step.decoded
        omega
      obtain ⟨rw₁,rs,rb,post⟩ := ih step.inv (fun x hx => valid x (by simp [hx])) rem cap
      refine ⟨by dsimp only; omega,by dsimp only; omega,Nat.add_le_add bytes rb,?_⟩
      intro t ok
      have tail := post t ok
      refine ⟨tail.inv,?_,tail.opened.trans step.opened,tail.buffered.trans step.buffered,
        Nat.le_trans tail.retained step.retained,?_⟩
      · rw [tail.count,step.count,List.length_cons]
        omega
      · have := tail.decoded
        have := step.decoded
        simp only [List.map_cons,List.sum_cons]
        omega

def meterEmitAll (L : Limits) (st : State) (o : Nat) : EmitMeter :=
  let order := meterPageOrder st
  let m := meterEmitLoop L o order.out.toList {st with opened := ∅, buffered := 0}
  {m with work := order.work + m.work, slots := order.slots + m.slots}

theorem meterEmitAll_eq (L : Limits) (st : State) (o : Nat) :
    (meterEmitAll L st o).out = emitAll L st o := by
  rw [emitAll_order]
  exact meterEmitLoop_eq ..

def emitAllWork (L : Limits) (i : Nat) := pageOrderWork i + (i * (1 + emitPageWork L i) + 1)

def emitAllSlots (i : Nat) := pageOrderSlots i + i * i

structure EmitAllPost (L : Limits) (i : Nat) (st t : State) : Prop where
  inv : StateInv L i t
  count : t.pages.size = st.pages.size + st.opened.size
  opened : t.opened = ∅
  buffered : t.buffered = 0
  retained : t.retained ≤ st.retained
  decoded : t.decoded ≤ st.decoded + bufferBytes st

/-- Total finalization work and storage, including sorting and all work
up to a failure. Packed copies never exceed the actual open payloads. -/
theorem StateInv.emitAll (h : StateInv L i st) (o : Nat) :
    let m := meterEmitAll L st o
    m.work ≤ emitAllWork L i ∧ m.slots ≤ emitAllSlots i ∧
    m.bytes ≤ bufferBytes st ∧ m.bytes ≤ L.maxDecodedBytes ∧
    ∀ t, m.out = .ok t → EmitAllPost L i st t := by
  have size := h.buffers.size
  have cap : st.opened.size ≤ i := by omega
  obtain ⟨eq,sort,alloc⟩ := meterPageOrder_bound cap
  obtain ⟨room,_,valid⟩ := h.buffers.toBufferShape.orderedPages
  obtain ⟨count,sum⟩ := orderedPages_totals st
  have length : (orderedPages st).toList.length = st.opened.size := by
    rw [Array.length_toList,count]
  have actual := h.buffers.actual
  obtain ⟨work,slots,bytes,post⟩ := h.clearOpened.emitLoop o (orderedPages st).toList valid
    (by simpa using room) (by simpa only [Nat.add_zero,sum] using actual)
  rw [length] at work slots
  rw [sum] at bytes
  simp only [meterEmitAll,eq,emitAllWork,emitAllSlots]
  refine ⟨Nat.add_le_add sort (Nat.le_trans work
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ cap) _)),
    Nat.add_le_add alloc (Nat.le_trans slots (Nat.mul_le_mul_right _ cap)),
    bytes,Nat.le_trans bytes (by omega),?_⟩
  intro t ok
  have done := post t ok
  refine ⟨done.inv,?_,done.opened,done.buffered,done.retained,?_⟩
  · rw [done.count,length]
  · simpa only [sum] using done.decoded

/-- Final output accounting is stated directly on the page array. -/
theorem EmitAllPost.output (h : EmitAllPost L i st t) :
    t.pages.size ≤ i ∧ pageBytes t.pages ≤ L.maxDecodedBytes ∧
    (∀ p ∈ t.pages, EmittedOK L p) ∧ t.retained + t.buffered ≤ L.maxRetainedBytes := by
  have size := h.inv.buffers.size
  have total := h.inv.buffers.total
  have retained := h.inv.store.retained
  rw [h.inv.decoded,h.buffered]
  exact ⟨by omega,by omega,h.inv.pages,by omega⟩

/-- A missing page is a successful no-op. An actual explicit failure
identifies an open page with no final stripe. -/
theorem StateInv.endPage_error (h : StateInv L i st) {e : Error}
    (err : Control.endPage L st p o = .error e) :
    e = .malformed .page o 0 6 ∧
    ∃ op u, st.close p = some (op,u) ∧ op.state.finalHeight = none := by
  unfold Control.endPage at err
  split at err
  · rename_i op u eq
    obtain ⟨_,_,close⟩ := h.close eq
    obtain ⟨missing,diag⟩ := (emitPage_error close.page close.available o e).mp err
    exact ⟨diag,op,u,eq,missing⟩
  · cases err

private theorem loop_error (h : StateInv L i st) (ops : List OpenPage)
    (valid : ∀ op ∈ ops, PageInv L op.state)
    (room : st.pages.size + ops.length + st.opened.size ≤ i)
    (available : st.decoded + st.buffered + (ops.map openBytes).sum ≤ L.maxDecodedBytes)
    {e : Error} (err : (meterEmitLoop L o ops st).out = .error e) :
    e = .malformed .page o 0 6 ∧ ∃ op ∈ ops, op.state.finalHeight = none := by
  induction ops generalizing st with
  | nil => cases err
  | cons op ops ih =>
    simp only [List.length_cons,List.map_cons,List.sum_cons] at room available
    have first := valid op (by simp)
    have cap : st.decoded + st.buffered + openBytes op ≤ L.maxDecodedBytes := by omega
    simp only [meterEmitLoop,meterEmitPage_eq] at err
    split at err
    · rename_i eq
      cases err
      obtain ⟨missing,diag⟩ := (emitPage_error first cap _ _).mp eq
      exact ⟨diag,op,by simp,missing⟩
    · rename_i u eq
      have step := h.emit first (by omega) cap eq
      have debit := step.decoded
      obtain ⟨diag,bad,mem,missing⟩ := ih step.inv (fun x hx => valid x (by simp [hx]))
        (by rw [step.count,step.opened]; omega) (by rw [step.buffered]; omega) err
      exact ⟨diag,bad,List.mem_cons_of_mem _ mem,missing⟩

theorem StateInv.emitAll_error (h : StateInv L i st) {e : Error}
    (err : Control.emitAll L st o = .error e) :
    e = .malformed .page o 0 6 ∧
    ∃ op ∈ (orderedPages st).toList, op.state.finalHeight = none := by
  obtain ⟨room,_,valid⟩ := h.buffers.toBufferShape.orderedPages
  rw [emitAll_order,← meterEmitLoop_eq] at err
  exact loop_error h.clearOpened _ valid (by simpa using room)
    (by simpa only [Nat.add_zero,(orderedPages_totals st).2] using h.buffers.actual) err

end JBIG2.Resources
