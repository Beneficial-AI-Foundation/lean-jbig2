import JBIG2Spec.Resources.Structure

/-!
# S3. Resource bounds for the public decoders (Plan §4, T.88 7.1, 8.2 and Annex D)

The meters follow each production pipeline to its first error or final
output. A StageBound gives exact result equality, a joint bound on work
plus allocation (hence a bound on each), and a successful output invariant.
WalkSafety also applies when later processing fails. It uses the actual
stored payloads, open buffers and emitted pages at segment boundaries.

Work is measured in the logical operations of the component meters.
Allocation adds packed and context bytes to logical slot and cell requests.
The caps are natural-number functions of the limits and input byte count.
They bound these traces independently of any particular allocator. They
exclude the supplied buffers, shared fixed tables, object headers, capacity
rounding, runtime stacks and the cost of machine arithmetic. The work cap
below is a proof bound. The decoder checks declared and derived quantities
at the corresponding guards, with the effective segment limits where
applicable. An earlier error can prevent reaching a guard.
-/

namespace JBIG2.Resources

open Control

variable {α : Type} {L : Limits} {opt : DecodeOptions} {inp : Input}
  {g : Structure} {st : State} {ns : List Node} {result : Except Error α}

/-- The input of the embedded control procedure. A missing globals stream
contributes zero bytes. -/
def embeddedInput (globals : Option ByteArray) (data : ByteArray) : Input :=
  {main := data,globals := globals.getD ByteArray.empty}

/-- The returned page is a valid emission and fits the total output cap.
Even the single-page API requires room for at least one page. -/
structure EmbeddedOutputOK (L : Limits) (p : Page) : Prop where
  count : 1 ≤ L.maxPages
  bytes : p.bitmap.data.size ≤ L.maxDecodedBytes
  page : EmittedOK L p

private def firstOutput (pages : Array Page) : Except Error Page :=
  match pages.toList with
  | p :: _ => .ok p
  | [] => .error (.malformed .decode 0 0 1)

/-- Meter the final list conversion and dispatch, including the empty
output error after an otherwise successful structure decode. -/
def mFirstOutput (pages : Array Page) : StepMeter Page :=
  let m := orderList pages
  let out := match m.2 with
    | p :: _ => Except.ok p
    | [] => .error (.malformed .decode 0 0 1)
  ⟨out,m.1 + 1,m.1⟩

private theorem firstOutput_bound {pages : Array Page} (ok : OutputOK L pages) :
    StageBound (mFirstOutput pages) (firstOutput pages) (2 * L.maxPages + 1)
      (EmbeddedOutputOK L) := by
  have count := ok.count
  simp only [mFirstOutput,orderList_eq]
  refine ⟨rfl,by dsimp only; omega,?_⟩
  intro p hit
  unfold firstOutput at hit
  split at hit
  · rename_i x xs eq
    cases hit
    have size := congrArg List.length eq
    rw [Array.length_toList,List.length_cons] at size
    have bytes := ok.bytes
    rw [pageBytes,eq,List.map_cons,List.sum_cons] at bytes
    refine ⟨by omega,Nat.le_trans (Nat.le_add_right ..) bytes,ok.pages _ ?_⟩
    have mem : p ∈ pages.toList := by rw [eq]; exact List.mem_cons_self
    simpa using mem
  · cases hit

/-- Standalone cost for parsing, validation, selection, the walk,
finalization and output ordering. -/
def fileCap (L : Limits) (bytes : Nat) :=
  decodePrefixCap L bytes + structureCap L bytes

/-- Embedded cost includes logical ordering of the two inputs, selection
and the final output conversion. The byte count covers both buffers. -/
def embeddedCap (L : Limits) (bytes : Nat) :=
  decodePrefixCap L bytes + (structureCap L bytes + (2 * L.maxPages + 1))

/-- Standalone resource trace for any options and any file organization. -/
def meterDecodeFile (L : Limits) (data : ByteArray) (opt : DecodeOptions) :
    StepMeter (Array Page) :=
  (mFilePrefix L data opt).bind (mStructure L opt {main := data})

/-- Embedded trace uses exactly the single-page selection made by the
embedded prefix after ordering and validating the graph. -/
def meterDecodeEmbedded (L : Limits) (globals : Option ByteArray) (data : ByteArray)
    (opt : DecodeOptions) : StepMeter Page :=
  let input := embeddedInput globals data
  (mEmbeddedPrefix L input opt).bind fun (graph,k) =>
    (mStructure L {opt with pages := .only k} input graph).bind mFirstOutput

private theorem file_bound (L : Limits) (data : ByteArray) (opt : DecodeOptions) :
    StageBound (meterDecodeFile L data opt) (decodeFile L data opt)
      (fileCap L data.size) (OutputOK L) := by
  rw [decodeFile_prefix]
  unfold fileCap meterDecodeFile
  apply (mFilePrefix_bound L data opt).bind
  intro graph ok
  exact mStructure_bound ok opt (by simp [inputBytes])

private theorem embedded_bound (L : Limits) (globals : Option ByteArray) (data : ByteArray)
    (opt : DecodeOptions) :
    StageBound (meterDecodeEmbedded L globals data opt) (decodeEmbedded L globals data opt)
      (embeddedCap L (inputBytes (embeddedInput globals data))) (EmbeddedOutputOK L) := by
  rw [decodeEmbedded_prefix]
  unfold embeddedCap meterDecodeEmbedded
  apply (mEmbeddedPrefix_bound L (embeddedInput globals data) opt).bind
  rintro ⟨graph,k⟩ ok
  apply (mStructure_bound ok.1 {opt with pages := .only k} (Nat.le_refl _)).bind
  intro pages output
  exact firstOutput_bound output

/-- What holds whenever the public call has reached a validated graph.
The two live bounds refer to sums over concrete payloads. An error at
the next reached node is the error of the entire public call. -/
structure WalkSafety (L : Limits) (opt : DecodeOptions) (inp : Input)
    (g : Structure) (result : Except Error α) : Prop where
  graph : PrefixOK L inp g
  live : ∀ {ns st}, List.IsPrefix ns g.nodes.toList → WalkPrefix L opt inp ns st →
    storeBytes st + bufferBytes st ≤ L.maxRetainedBytes ∧
    pageBytes st.pages + bufferBytes st ≤ L.maxDecodedBytes
  failure : ∀ {ns st n e}, List.IsPrefix (ns ++ [n]) g.nodes.toList →
    WalkPrefix L opt inp ns st → walkNode L opt inp st ns.length n = .error e →
    result = .error e

private theorem replay (p : WalkPrefix L opt inp ns st) (tail : List Node) :
    walkWith fast L opt inp (ns ++ tail) 0 {} =
      walkWith fast L opt inp tail ns.length st := by
  induction p generalizing tail with
  | start => rfl
  | advance _ ok ih =>
    rw [List.append_assoc,ih,List.singleton_append,walkWith_cons,ok]
    simp only [List.length_append,List.length_singleton]
    rfl

private theorem safe_walk (h : PrefixOK L inp g)
    (propagate : ∀ e, decodeStructure L opt inp g = .error e → result = .error e) :
    WalkSafety L opt inp g result := by
  refine ⟨h,fun pre p => h.live pre p,?_⟩
  intro ns st n e pre reached failed
  obtain ⟨tail,eq⟩ := pre
  apply propagate
  unfold decodeStructure
  rw [← eq,List.append_assoc,replay reached,List.singleton_append,walkWith_cons,failed]
  rfl

/-- Any entered scalar check above its effective bound stops its
continuation with the exact limit kind, stage, offset and two values. -/
theorem s3_guard (L : Limits) (k : LimitKind) (n : Nat) (s : Stage) (o : Nat)
    (next : Unit → Except Error α) (over : L.get k < n) :
    (L.check k n s o >>= next) = .error (.limitExceeded k s o n (L.get k)) := by
  rw [(L.check_eq_error_iff k n s o).mpr over]
  rfl

/-- In particular an actual segment error, including any size or work
guard rejection, is preserved through the rest of the public pipeline. -/
theorem WalkSafety.step_error (h : WalkSafety L opt inp g result) {n : Node} {e : Error}
    (pre : List.IsPrefix (ns ++ [n]) g.nodes.toList) (p : WalkPrefix L opt inp ns st)
    (active : opt.pages.decodes (pageOf n) = true)
    (fail : Control.step L opt inp st ns.length n = .error e) : result = .error e := by
  apply h.failure pre p
  rw [walkNode,ite_eq_left active,fail]
  rfl

/-- A continued step releases references before testing the combined
retained charge. If this check is exceeded, the public call reports it
at the data offset of that exact segment. -/
theorem WalkSafety.retained_excess (h : WalkSafety L opt inp g result) {n : Node} {t : State}
    (pre : List.IsPrefix (ns ++ [n]) g.nodes.toList) (p : WalkPrefix L opt inp ns st)
    (active : opt.pages.decodes (pageOf n) = true)
    (step : Control.step L opt inp st ns.length n = .ok (.cont t))
    (over : let u := releaseReferred opt t n
            L.maxRetainedBytes < u.retained + u.buffered) :
    let u := releaseReferred opt t n
    result = .error (.limitExceeded .retainedBytes .page n.seg.dataStart
      (u.retained + u.buffered) L.maxRetainedBytes) := by
  apply h.failure pre p
  rw [walkNode,ite_eq_left active,step]
  exact s3_guard L .retainedBytes _ .page n.seg.dataStart
    (fun _ => .ok (Next.cont (releaseReferred opt t n))) over

/-- Any continued step from a reached prefix has separately bounded
stored and decoded payloads even before releases. The combined retained
guard can still reject this continuation. -/
theorem WalkSafety.before_release (h : WalkSafety L opt inp g result) {n : Node} {t : State}
    (pre : List.IsPrefix (ns ++ [n]) g.nodes.toList) (p : WalkPrefix L opt inp ns st)
    (step : Control.step L opt inp st ns.length n = .ok (.cont t)) :
    StateInv L (ns.length + 1) t ∧ storeBytes t ≤ L.maxRetainedBytes ∧
    pageBytes t.pages + bufferBytes t ≤ L.maxDecodedBytes := by
  have graph := h.graph.graph
  have count := Nat.le_trans pre.length_le (show g.nodes.toList.length ≤ L.maxSegments by
    simpa using graph.nodes)
  rw [List.length_append,List.length_singleton] at count
  have idx := Nat.le_trans (Nat.le_succ _) count
  have old := p.inv idx (fun x mem => graph.walkRefs x (pre.subset (List.mem_append_left _ mem)))
  have refs := graph.walkRefs n (pre.subset (by simp))
  have valid : StateInv L (ns.length + 1) t :=
    (meterControlStep_bound old.state opt inp refs idx (Nat.le_refl _)).post _ step
  exact ⟨valid,valid.actual.1,valid.actual.2.1⟩

/-- If the actual remaining payloads exceed the live limit, so does
the checked ledger. The reported request is that ledger total. -/
theorem WalkSafety.payload_excess (h : WalkSafety L opt inp g result) {n : Node} {t : State}
    (pre : List.IsPrefix (ns ++ [n]) g.nodes.toList) (p : WalkPrefix L opt inp ns st)
    (active : opt.pages.decodes (pageOf n) = true)
    (step : Control.step L opt inp st ns.length n = .ok (.cont t))
    (over : let u := releaseReferred opt t n
            L.maxRetainedBytes < storeBytes u + bufferBytes u) :
    let u := releaseReferred opt t n
    result = .error (.limitExceeded .retainedBytes .page n.seg.dataStart
      (u.retained + u.buffered) L.maxRetainedBytes) := by
  have inv := (h.before_release pre p step).1.releaseReferred opt n
  exact h.retained_excess pre p active step
    (Nat.lt_of_lt_of_le over (Nat.add_le_add inv.store.sum inv.buffers.sum))

/-- **S3 for standalone files.** No parser, option or well-formedness
hypotheses. The first conjunct bounds the entire trace, also on failure.
On success the number and total packed bytes of returned pages fit the
limits and each page has the emitted shape. The second conjunct gives
live bounds and error propagation at each reached segment boundary. -/
theorem s3_decodeFile (L : Limits) (data : ByteArray) (opt : DecodeOptions) :
    StageBound (meterDecodeFile L data opt) (decodeFile L data opt)
      (fileCap L data.size) (OutputOK L) ∧
    ∀ g, filePrefix L data opt = .ok g →
      WalkSafety L opt {main := data} g (decodeFile L data opt) := by
  refine ⟨file_bound ..,?_⟩
  intro g ok
  apply safe_walk ((mFilePrefix_bound L data opt).post g ok)
  intro e failed
  rw [decodeFile_prefix,ok]
  exact failed

/-- **S3 for embedded streams.** Charge both supplied buffers even on
failure. On success the returned page satisfies the packed output cap.
At reached boundaries the live bounds and error propagation refer to
the exact single-page selection made by the production decoder. -/
theorem s3_decodeEmbedded (L : Limits) (globals : Option ByteArray) (data : ByteArray)
    (opt : DecodeOptions) :
    let input := embeddedInput globals data
    StageBound (meterDecodeEmbedded L globals data opt) (decodeEmbedded L globals data opt)
      (embeddedCap L (inputBytes input)) (EmbeddedOutputOK L) ∧
    ∀ g k, embeddedPrefix L input opt = .ok (g,k) →
      WalkSafety L {opt with pages := .only k} input g (decodeEmbedded L globals data opt) := by
  refine ⟨embedded_bound ..,?_⟩
  intro g k ok
  apply safe_walk ((mEmbeddedPrefix_bound L _ opt).post (g,k) ok).1
  intro e failed
  rw [decodeEmbedded_prefix]
  unfold embeddedInput at ok failed
  simp only [ok,bind,Except.bind,failed]

/-- Separate consequences for work and cumulative logical allocation.
Both apply without any condition on the outcome. -/
theorem StageBound.resources {m : StepMeter α} {cap : Nat} {P : α → Prop}
    (h : StageBound m result cap P) : m.work ≤ cap ∧ m.alloc ≤ cap :=
  ⟨Nat.le_trans (Nat.le_add_right ..) h.cost,Nat.le_trans (Nat.le_add_left ..) h.cost⟩

end JBIG2.Resources
