import JBIG2Spec.Resources.Buffers
import JBIG2Spec.Resources.Stored

/-!
# Decoder state accounting between operations

The node index bounds store entries and emitted plus open pages. Count the
actual packed payloads in both maps and the page array, even if two entries
share a bitmap. The decoded cap covers emitted plus open bytes. The retained
counter has its own cap. A combined live-buffer check may be applied after
the current node's releases.
-/

namespace JBIG2.Resources

open Control

def pageBytes (pages : Array Page) : Nat :=
  (pages.toList.map (fun p => p.bitmap.data.size)).sum

theorem pageBytes_push (pages : Array Page) (p : Page) :
    pageBytes (pages.push p) = pageBytes pages + p.bitmap.data.size := by
  simp [pageBytes,List.sum_append]

structure EmittedOK (L : Limits) (p : Page) : Prop where
  fits : Fits L p.bitmap
  width : p.bitmap.width = p.info.width
  known : p.info.height ≠ unknownPageHeight → p.bitmap.height = p.info.height
  stripe : p.info.height = unknownPageHeight → p.info.striped = true ∧ 0 < p.bitmap.height
  pixel : p.defaultPixel = p.info.flags.defaultPixel

structure StateInv (L : Limits) (i : Nat) (st : State) : Prop where
  store : StoredInv L i st
  buffers : BufferInv L i st
  decoded : pageBytes st.pages = st.decoded
  pages : ∀ p ∈ st.pages, EmittedOK L p

variable {L : Limits} {i j p o : Nat} {st t : State} {ps : PageState} {op : OpenPage}
  {node : Node} {s : Stored} {keep : Bool}

theorem state_empty (L : Limits) : StateInv L 0 {} :=
  ⟨store_empty ..,buffer_empty _,rfl,by simp⟩

theorem StateInv.weaken (h : StateInv L i st) (le : i ≤ j) : StateInv L j st :=
  ⟨h.store.weaken le,h.buffers.weaken le,h.decoded,h.pages⟩

theorem pageInv_forSegment (L : Limits) (len : Nat) (ps : PageState) :
    PageInv (L.forSegment len) ps ↔ PageInv L ps := by
  constructor <;> intro h <;> exact ⟨h.side,h.area,h.fits,h.width,h.known,h.stripe⟩

theorem stateInv_forSegment (L : Limits) (len i : Nat) (st : State) :
    StateInv (L.forSegment len) i st ↔ StateInv L i st := by
  constructor
  · intro h
    refine ⟨(storedInv_forSegment ..).mp h.store,
      ⟨⟨h.buffers.sum,h.buffers.size,?_⟩,h.buffers.total⟩,h.decoded,?_⟩
    · intro p op get
      obtain ⟨key,valid⟩ := h.buffers.valid p op get
      exact ⟨key,(pageInv_forSegment ..).mp valid⟩
    · intro p hp
      have v := h.pages p hp
      exact ⟨v.fits,v.width,v.known,v.stripe,v.pixel⟩
  · intro h
    refine ⟨(storedInv_forSegment ..).mpr h.store,
      ⟨⟨h.buffers.sum,h.buffers.size,?_⟩,h.buffers.total⟩,h.decoded,?_⟩
    · intro p op get
      obtain ⟨key,valid⟩ := h.buffers.valid p op get
      exact ⟨key,(pageInv_forSegment ..).mpr valid⟩
    · intro p hp
      have v := h.pages p hp
      exact ⟨v.fits,v.width,v.known,v.stripe,v.pixel⟩

theorem StateInv.actual (h : StateInv L i st) :
    storeBytes st ≤ L.maxRetainedBytes ∧
    pageBytes st.pages + bufferBytes st ≤ L.maxDecodedBytes ∧
    storeBytes st + bufferBytes st + pageBytes st.pages ≤
      L.maxRetainedBytes + L.maxDecodedBytes ∧
    st.store.size ≤ i ∧ st.pages.size + st.opened.size ≤ i := by
  rw [h.decoded]
  exact ⟨Nat.le_trans h.store.sum h.store.retained,h.buffers.actual,h.buffers.live h.store,
    h.store.size,h.buffers.size⟩

theorem StateInv.combined (h : StateInv L i st)
    (guarded : st.retained + st.buffered ≤ L.maxRetainedBytes) :
    storeBytes st + bufferBytes st ≤ L.maxRetainedBytes :=
  h.buffers.toBufferShape.combined h.store guarded

/-- The page fields are unchanged by a store-only operation. -/
theorem StateInv.storeFrame (h : StateInv L i st) (le : i ≤ j) (valid : StoredInv L j t)
    (opened : t.opened = st.opened) (buffered : t.buffered = st.buffered)
    (pages : t.pages = st.pages) (decoded : t.decoded = st.decoded) : StateInv L j t := by
  have b := h.buffers.weaken le
  refine ⟨valid,⟨⟨?_,?_,?_⟩,?_⟩,?_,?_⟩
  · rw [bufferBytes,opened,buffered]; exact b.sum
  · rw [pages,opened]; exact b.size
  · rw [opened]; exact b.valid
  · rw [decoded,buffered]; exact b.total
  · rw [pages,decoded]; exact h.decoded
  · rw [pages]; exact h.pages

/-- Page operations can reuse the store, including on a close before emission. -/
theorem StateInv.pageFrame (h : StateInv L i st) (le : i ≤ j) (valid : BufferInv L j t)
    (store : t.store = st.store) (retained : t.retained = st.retained)
    (pages : t.pages = st.pages) (decoded : t.decoded = st.decoded) : StateInv L j t := by
  have v := h.store.weaken le
  refine ⟨⟨?_,?_,?_,?_⟩,valid,?_,?_⟩
  · rw [storeBytes,store,retained]; exact v.sum
  · rw [retained]; exact v.retained
  · rw [store]; exact v.size
  · rw [store]; exact v.valid
  · rw [pages,decoded]; exact h.decoded
  · rw [pages]; exact h.pages

theorem StateInv.drop (h : StateInv L i st) (d : StoreDrop st t) : StateInv L i t :=
  h.storeFrame (Nat.le_refl _) (h.store.drop d) d.opened d.buffered d.pages d.decoded

theorem StateInv.release (h : StateInv L i st) (j : Nat) : StateInv L i (st.release j) :=
  h.drop (store_release st j)

theorem StateInv.releasePage (h : StateInv L i st) (p : Nat) : StateInv L i (st.releasePage p) :=
  h.drop (store_releasePage st p)

theorem StateInv.releaseReferred (h : StateInv L i st) (opt : DecodeOptions) (node : Node) :
    StateInv L i (Control.releaseReferred opt st node) :=
  h.drop (meterReleaseReferred_eq opt st node).2

theorem StateInv.consume (h : StateInv L i st) (node : Node) :
    StateInv L i (match node.refs with | [] => st | j :: _ => st.release j) := by
  cases node.refs with
  | nil => exact h
  | cons j => exact h.release j

theorem StateInv.put (h : StateInv L i st) (valid : StoredOK L s)
    (ok : st.put L j p s keep o = .ok t) : StateInv L (i+1) t := by
  have step := h.store.put valid ok
  exact h.storeFrame (Nat.le_succ _) step.inv step.opened step.buffered step.pages step.decoded

/-- Full cost and diagnostic on the retained insertion path, including
replacement of an existing key and the no-retention path. -/
theorem StateInv.meterPut (h : StateInv L i st) (valid : StoredOK L s)
    (j p : Nat) (keep : Bool) (o : Nat) :
    let m := Resources.meterPut L st j p s keep o
    m.2 = st.put L j p s keep o ∧ m.1 ≤ putBudget L ∧
    (∀ e, m.2 = .error e ↔ keep = true ∧
      L.maxRetainedBytes < st.retained + s.bytes + st.buffered ∧
      e = .limitExceeded .retainedBytes .page o (st.retained + s.bytes + st.buffered)
        L.maxRetainedBytes) ∧
    ∀ t, m.2 = .ok t → StateInv L (i+1) t := by
  dsimp only
  rw [meterPut_eq]
  exact ⟨rfl,h.store.putWork (stored_costs L) j p valid keep o,(fun _ => store_put_error ..),
    fun _ ok => h.put valid ok⟩

theorem StateInv.openNew (h : StateInv L i st) (valid : PageInv L ps)
    (le : st.decoded + st.buffered + ps.bitmap.data.size ≤ L.maxDecodedBytes)
    (p j : Nat) : StateInv L (i+1) (st.openNew p j ps) :=
  h.pageFrame (Nat.le_succ _) (h.buffers.openNew valid le p j) rfl rfl rfl rfl

theorem StateInv.openBuffer (h : StateInv L i st) (p j : Nat) (pi : PageInfo) (o : Nat) :
    let m := meterOpenBuffer L st p j pi o
    m.out = Resources.openBuffer L st p j pi o ∧
    m.work ≤ 3 + maxPacked L ∧ m.bytes ≤ maxPacked L ∧
    (∀ e, m.out = .error e → m.bytes = 0) ∧
    ∀ t, m.out = .ok t → StateInv L (i+1) t ∧ t.buffered = st.buffered + m.bytes := by
  obtain ⟨work,bytes,err,post⟩ := h.buffers.openBuffer p j pi o
  refine ⟨meterOpenBuffer_eq ..,work,bytes,err,?_⟩
  intro t ok
  obtain ⟨b,size,store,retained,decoded,pages⟩ := post t ok
  exact ⟨h.pageFrame (Nat.le_succ _) b store retained pages decoded,size⟩

theorem StateInv.updatePage (h : StateInv L i st) (valid : PageInv L ps)
    (ok : Control.updatePage L st node ps o = .ok t) : StateInv L i t := by
  obtain ⟨b,_,store,retained,decoded,pages⟩ := h.buffers.toBufferShape.updatePage valid ok
  exact h.pageFrame (Nat.le_refl _) b store retained pages decoded

theorem StateInv.meterUpdate (h : StateInv L i st) (valid : PageInv L ps)
    (node : Node) (o : Nat) :
    let m := meterUpdatePage L st node ps o
    let t := st.setPage (pageOf node) ps
    m.2 = Control.updatePage L st node ps o ∧ m.1 ≤ 3 ∧
    (∀ e, m.2 = .error e ↔ L.maxDecodedBytes < t.decoded + t.buffered ∧
      e = .limitExceeded .decodedBytes .page o (t.decoded + t.buffered) L.maxDecodedBytes) ∧
    ∀ u, m.2 = .ok u → StateInv L i u := by
  obtain ⟨eq,work⟩ := meterUpdatePage_eq L st node ps o
  dsimp only
  rw [eq]
  exact ⟨rfl,work,(fun _ => updatePage_error ..),fun _ ok => h.updatePage valid ok⟩

/-- The page row count and clipped placement proofs supply PageUpdate.
This identifies the amount charged by the guard with actual packed growth. -/
theorem StateInv.grow (h : StateInv L i st) {bytes : Nat} {before : PageState}
    (opened : Control.openPage st node = .ok before)
    (change : PageUpdate L before ps bytes)
    (ok : Control.updatePage L st node ps o = .ok t) :
    StateInv L i t ∧ t.buffered = st.buffered + bytes := by
  refine ⟨h.updatePage change.valid ok,?_⟩
  obtain ⟨_,eq,_⟩ := h.buffers.toBufferShape.updatePage change.valid ok
  rw [eq]
  simp only [Control.openPage,State.page?] at opened
  cases get : st.opened.get? (pageOf node) with
  | none => rw [get] at opened; cases opened
  | some op =>
    rw [get] at opened
    cases opened
    exact h.buffers.toBufferShape.growth get change

theorem StateInv.close (h : StateInv L i st) (ok : st.close p = some (op,t)) :
    StateInv L i t ∧ op.number = p ∧ BufferClose L i st op t := by
  obtain ⟨key,c⟩ := h.buffers.close ok
  exact ⟨h.pageFrame (Nat.le_refl _) c.inv c.store c.retained c.pages c.decoded,key,c⟩

theorem StateInv.clearOpened (h : StateInv L i st) :
    StateInv L i {st with opened := ∅, buffered := 0} := by
  refine h.pageFrame (Nat.le_refl _) ⟨⟨Nat.le_of_eq (mapSum_empty openBytes),?_,?_⟩,?_⟩
    rfl rfl rfl rfl
  · have := h.buffers.size
    simp
    omega
  · simp
  · have := h.buffers.total
    dsimp only
    omega

/-- A known height is unchanged. An unknown height is determined by an
actual stripe end, strictly inside the accumulated page buffer. -/
theorem emitted_finish {b : Bitmap} (valid : PageInv L op.state)
    (ok : op.state.finish o = .ok b) :
    EmittedOK L ⟨op.number,op.state.info,b,op.state.defaultPixel⟩ ∧
      b.data.size ≤ openBytes op := by
  obtain ⟨_,_,post⟩ := pageFinish_bound valid o
  rw [meterPageFinish_eq,ok] at post
  obtain ⟨final,width,fit,_,small,_⟩ := post
  refine ⟨⟨fit,width,?_,?_,rfl⟩,small⟩
  · intro known
    have k : op.state.unknownHeight = false := by
      simp only [PageState.unknownHeight,decide_eq_false_iff_not]
      exact known
    simp [PageState.finalHeight,k] at final
    exact final.symm
  · intro unknown
    have k : op.state.unknownHeight = true := by
      simp only [PageState.unknownHeight,decide_eq_true_eq]
      exact unknown
    cases e : op.state.endRow with
    | none => simp [PageState.finalHeight,k,e] at final
    | some row =>
      simp [PageState.finalHeight,k,e] at final
      exact ⟨(valid.stripe row e).1,show 0 < b.height by omega⟩

/-- Common post-state of successful explicit and end-of-input emissions. -/
structure Emission (L : Limits) (i : Nat) (st : State) (op : OpenPage) (t : State) : Prop where
  inv : StateInv L i t
  opened : t.opened = st.opened
  buffered : t.buffered = st.buffered
  count : t.pages.size = st.pages.size + 1
  decoded : t.decoded ≤ st.decoded + openBytes op
  retained : t.retained ≤ st.retained

theorem StateInv.emit (h : StateInv L i st) (valid : PageInv L op.state)
    (room : st.pages.size + 1 + st.opened.size ≤ i)
    (available : st.decoded + st.buffered + openBytes op ≤ L.maxDecodedBytes)
    (ok : emitPage L st op o = .ok t) : Emission L i st op t := by
  simp only [emitPage,fast,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · cases ok
  rename_i b finish
  split at ok
  · cases ok
  cases ok
  obtain ⟨page,small⟩ := emitted_finish valid finish
  let next : State := {st with
    decoded := st.decoded + packedBytes b.width b.height
    pages := st.pages.push ⟨op.number,op.state.info,b,op.state.defaultPixel⟩}
  have debit : packedBytes b.width b.height ≤ openBytes op := by
    rw [b.size_eq] at small
    exact small
  have built : StateInv L i next := by
    refine ⟨⟨h.store.sum,h.store.retained,h.store.size,h.store.valid⟩,
      ⟨⟨h.buffers.sum,?_,h.buffers.valid⟩,?_⟩,?_,?_⟩
    · simpa only [next,Array.size_push] using room
    · dsimp only [next]
      omega
    · dsimp only [next]
      rw [pageBytes_push,h.decoded,b.size_eq]
      rfl
    · intro p mem
      exact (Array.mem_push.mp mem).elim (h.pages p) (fun e => e.symm ▸ page)
  have release := store_releasePage next op.number
  refine ⟨built.drop release,release.opened,release.buffered,?_,?_,release.retained⟩
  · rw [release.pages]
    exact Array.size_push ..
  · rw [release.decoded]
    exact Nat.add_le_add_left debit _

end JBIG2.Resources
