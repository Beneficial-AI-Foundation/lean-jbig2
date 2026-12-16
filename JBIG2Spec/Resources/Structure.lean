import JBIG2Spec.Resources.Walk
import JBIG2Spec.Resources.Emit
import JBIG2Spec.Resources.Prefix

/-!
# Control procedure for a validated graph (Plan §4 S3, T.88 7.1 and 8.2)

Walk the nodes, finish remaining pages in page information order, then
reorder the emitted array. The first error stops the meter. Finalization
charges both cumulative slots and packed crop requests. Those requests
are bounded by the live open buffers at the end of the walk, which fit
both the retained and decoded limits. Output ordering shares payloads.
-/

namespace JBIG2.Resources

open Control

variable {L : Limits} {inp : Input} {g : Structure} {st : State}
  {i bytes : Nat} {opt : DecodeOptions}

/-- Flatten the finalization meter without changing the first error. -/
def mEmitAll (L : Limits) (st : State) : StepMeter State :=
  let m := meterEmitAll L st 0
  ⟨m.out,m.work,m.slots + m.bytes⟩

/-- Cost of sorting, finishing, appending pages and releasing stored results. -/
def emitAllCap (L : Limits) (i : Nat) :=
  emitAllWork L i + (emitAllSlots i + min L.maxDecodedBytes L.maxRetainedBytes)

/-- A walk boundary bounds the actual packed copy requests even if
finishing a later striped page fails. -/
theorem WalkInv.mEmitAll (h : WalkInv L i st) :
    StageBound (Resources.mEmitAll L st) (emitAll L st 0) (emitAllCap L i)
      (EmitAllPost L i st) := by
  obtain ⟨work,slots,packed,decoded,post⟩ := h.state.emitAll 0
  have live : bufferBytes st ≤ L.maxRetainedBytes :=
    Nat.le_trans (Nat.le_add_left ..) h.actual
  have eq := meterEmitAll_eq L st 0
  exact ⟨eq,Nat.add_le_add work (Nat.add_le_add slots
    (Nat.le_min.mpr ⟨decoded,Nat.le_trans packed live⟩)),fun t ok => post t (eq.trans ok)⟩

/-- Meter the production control procedure after validation and selection. -/
def mStructure (L : Limits) (opt : DecodeOptions) (inp : Input) (g : Structure) :
    StepMeter (Array Page) :=
  (mWalkGraph L opt inp g).bind fun walked =>
    (mEmitAll L walked).bind fun emitted => mOrder g emitted.pages

/-- Uniform work plus cumulative logical allocation for decodeStructure. -/
def structureCap (L : Limits) (bytes : Nat) :=
  walkGraphBudget L bytes + (emitAllCap L L.maxSegments + orderCap L)

/-- Exact success or failure, with cost independent of the selected page.
The prefix supplies the graph bounds and unique output ordering keys. -/
theorem mStructure_bound (h : PrefixOK L inp g) (opt : DecodeOptions)
    (size : inputBytes inp ≤ bytes) :
    StageBound (mStructure L opt inp g) (decodeStructure L opt inp g)
      (structureCap L bytes) (OutputOK L) := by
  unfold mStructure decodeStructure structureCap
  apply (mWalkGraph_bound h.graph opt size).bind
  intro walked walk
  apply walk.mEmitAll.bind
  intro emitted done
  exact done.inv.mOrder h.graph (Nat.le_refl _) h.unique

/-- Actual live payloads at any reached segment boundary, including
prefixes of a failing walk. Emitted pages and open buffers fit together
within the decoded budget. The shared open buffers also count as retained. -/
theorem PrefixOK.live (h : PrefixOK L inp g) {ns : List Node}
    (pre : List.IsPrefix ns g.nodes.toList) (p : WalkPrefix L opt inp ns st) :
    storeBytes st + bufferBytes st ≤ L.maxRetainedBytes ∧
    pageBytes st.pages + bufferBytes st ≤ L.maxDecodedBytes := by
  have count := Nat.le_trans pre.length_le (show g.nodes.toList.length ≤ L.maxSegments by
    simpa using h.graph.nodes)
  have inv := p.inv count (fun n mem => h.graph.walkRefs n (pre.subset mem))
  exact ⟨inv.actual,inv.state.actual.2.1⟩

/-- Ordering cannot fail. A failure after a successful walk is the missing
final stripe of an open page, reported at offset zero by emitAll. -/
theorem decodeStructure_error (h : PrefixOK L inp g) {e : Error}
    (err : decodeStructure L opt inp g = .error e) :
    walk L opt inp g.nodes.toList 0 {} = .error e ∨
    ∃ t, walk L opt inp g.nodes.toList 0 {} = .ok t ∧ WalkInv L L.maxSegments t ∧
      emitAll L t 0 = .error e ∧ e = .malformed .page 0 0 6 ∧
      ∃ op ∈ (orderedPages t).toList, op.state.finalHeight = none := by
  simp only [decodeStructure,bind,Except.bind,pure,Except.pure] at err
  split at err
  · rename_i _ failed
    cases err
    exact .inl failed
  rename_i t ok
  have inv := (mWalkGraph_bound h.graph opt (Nat.le_refl (inputBytes inp))).post t ok
  split at err
  · rename_i _ failed
    cases err
    exact .inr ⟨t,ok,inv,failed,inv.state.emitAll_error failed⟩
  · cases err

/-- A successful output has the prescribed number order and never needs
more payload bytes than the emitted pages plus the buffers at walk exit. -/
theorem decodeStructure_output (h : PrefixOK L inp g) {pages : Array Page}
    (ok : decodeStructure L opt inp g = .ok pages) :
    OutputOK L pages ∧ (pages.toList.map Page.number).Sublist (pageNumbers g) ∧
    ∃ t, walk L opt inp g.nodes.toList 0 {} = .ok t ∧ WalkInv L L.maxSegments t ∧
      pageBytes pages ≤ pageBytes t.pages + bufferBytes t := by
  refine ⟨(mStructure_bound h opt (Nat.le_refl _)).post pages ok,?_⟩
  simp only [decodeStructure,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · cases ok
  rename_i t walked
  have inv := (mWalkGraph_bound h.graph opt (Nat.le_refl (inputBytes inp))).post t walked
  split at ok
  · cases ok
  rename_i u emitted
  cases ok
  have done := inv.mEmitAll.post u emitted
  refine ⟨orderPages_numbers ..,t,walked,inv,
    Nat.le_trans (orderPages_bytes h.unique u.pages) ?_⟩
  rw [done.inv.decoded,inv.state.decoded]
  exact done.decoded

end JBIG2.Resources
