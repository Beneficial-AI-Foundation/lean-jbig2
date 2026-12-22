import JBIG2Spec.Resources.Control
import JBIG2Spec.Resources.Graph

/-!
# Production segment walk

Only a decoded continuation performs a combined byte check. Skipping
still releases references, and stopping preserves the incoming state.
Meter the first error and every preceding node. Track the combined
retained and open-page charge at every reached segment boundary.
-/

namespace JBIG2.Resources

open Control

variable {L : Limits} {i j bytes : Nat} {st t : State} {n : Node}
  {opt : DecodeOptions} {inp : Input} {g : Structure}

/-- Invariant between segments, after any releases and live check. -/
structure WalkInv (L : Limits) (i : Nat) (st : State) : Prop where
  state : StateInv L i st
  live : st.retained + st.buffered ≤ L.maxRetainedBytes

theorem WalkInv.actual (h : WalkInv L i st) :
    storeBytes st + bufferBytes st ≤ L.maxRetainedBytes :=
  h.state.combined h.live

theorem WalkInv.empty (L : Limits) : WalkInv L 0 {} :=
  ⟨state_empty L,Nat.zero_le _⟩

theorem WalkInv.weaken (h : WalkInv L i st) (le : i ≤ j) : WalkInv L j st :=
  ⟨h.state.weaken le,h.live⟩

private theorem bind_stop {α : Type} {x : Except Error α} {f : α → Except Error Next}
    (h : (x >>= f) = .ok (.stop t)) : ∃ a, f a = .ok (.stop t) := by
  cases x with
  | error => cases h
  | ok a => exact ⟨a,h⟩

theorem controlStep_stop {s : Stages} (ok : Control.step L opt inp st i n s = .ok (.stop t)) :
    t = st := by
  unfold Control.step at ok
  obtain ⟨r,ok⟩ := bind_stop ok
  dsimp only at ok
  cases e : n.type <;> simp only [e] at ok <;>
    repeat' first | exact rfl | (cases ok <;> rfl) | (obtain ⟨a,ok⟩ := bind_stop ok) | split at ok

def walkRelease (L : Limits) (opt : DecodeOptions) (st : State) (n : Node)
    (check : Bool) : Except Error Next :=
  let t := releaseReferred opt st n
  if check then do
    L.check .retainedBytes (t.retained + t.buffered) .page n.seg.dataStart
    pure (.cont t)
  else .ok (.cont t)

/-- The release meter counts retention tests and debits. Charge one
zipIdx cell per referred index when the list is constructed. -/
def mWalkRelease (L : Limits) (opt : DecodeOptions) (st : State) (n : Node)
    (check : Bool) : StepMeter Next :=
  let m := meterReleaseReferred opt st n
  let r := if check then do
      L.check .retainedBytes (m.2.retained + m.2.buffered) .page n.seg.dataStart
      pure (Next.cont m.2)
    else .ok (Next.cont m.2)
  ⟨r,m.1 + (if check then 1 else 0),if opt.graph.deadRefs then 0 else n.refs.length⟩

def walkReleaseBudget (L : Limits) : Nat :=
  releaseRefsBudget L + 1 + L.maxReferredSegments

def WalkNext (L : Limits) (i : Nat) : Next → Prop
  | .stop t | .cont t => WalkInv L (i+1) t

theorem mWalkRelease_bound (h : StateInv L (i+1) st) (opt : DecodeOptions)
    (refs : n.refs.length ≤ L.maxReferredSegments) (check : Bool)
    (skip : check = false → st.retained + st.buffered ≤ L.maxRetainedBytes) :
    StageBound (mWalkRelease L opt st n check) (walkRelease L opt st n check)
      (walkReleaseBudget L) (WalkNext L i) := by
  obtain ⟨eq,drop⟩ := meterReleaseReferred_eq opt st n
  refine ⟨by simp only [walkRelease,mWalkRelease,eq],?_,?_⟩
  · have cost := (h.store.releaseReferred (stored_costs L) opt refs).1
    dsimp only [mWalkRelease,walkReleaseBudget]
    split <;> split <;> omega
  · intro x ok
    have valid := h.releaseReferred opt n
    cases check with
    | false =>
      cases ok
      exact ⟨valid,drop.combined (skip rfl)⟩
    | true =>
      let t := releaseReferred opt st n
      cases guard : L.check .retainedBytes (t.retained + t.buffered) .page n.seg.dataStart with
      | error =>
        simp [walkRelease,← show t = releaseReferred opt st n from rfl,guard,bind,Except.bind] at ok
      | ok u =>
        cases u
        simp [walkRelease,← show t = releaseReferred opt st n from rfl,guard,bind,Except.bind] at ok
        cases ok
        exact ⟨valid,(L.check_ok_iff ..).mp guard⟩

def walkNode (L : Limits) (opt : DecodeOptions) (inp : Input) (st : State)
    (i : Nat) (n : Node) : Except Error Next :=
  if opt.pages.decodes (pageOf n) then
    Control.step L opt inp st i n >>= fun
      | .stop t => .ok (.stop t)
      | .cont t => walkRelease L opt t n true
  else walkRelease L opt st n false

def mWalkNode (L : Limits) (opt : DecodeOptions) (inp : Input) (st : State)
    (i : Nat) (n : Node) : StepMeter Next :=
  (if opt.pages.decodes (pageOf n) then
    (meterControlStep L opt inp st i n).bind fun
      | .stop t => StepMeter.done (.stop t)
      | .cont t => mWalkRelease L opt t n true
  else mWalkRelease L opt st n false).charge 1 0

def walkNodeBudget (L : Limits) (bytes : Nat) : Nat :=
  1 + (controlStepBudget L L.maxSegments bytes + walkReleaseBudget L)

/-- All successful boundaries, including the stopping node, preserve
both the ledger invariant and the combined byte limit. -/
theorem mWalkNode_bound (h : WalkInv L i st) (opt : DecodeOptions)
    (refs : n.refs.length ≤ L.maxReferredSegments) (idx : i ≤ L.maxSegments)
    (size : inputBytes inp ≤ bytes) :
    StageBound (mWalkNode L opt inp st i n) (walkNode L opt inp st i n)
      (walkNodeBudget L bytes) (WalkNext L i) := by
  unfold mWalkNode walkNode walkNodeBudget
  apply StageBound.charge _ (Nat.le_refl 1)
  split
  · have b := meterControlStep_bound h.state opt inp refs idx size
    have stronger : StageBound _ _ _ (fun x =>
        NextInv L i x ∧ Control.step L opt inp st i n = .ok x) :=
      ⟨b.eq,b.cost,fun x ok => ⟨b.post x ok,ok⟩⟩
    apply stronger.bind
    intro x hx
    cases x with
    | cont t => exact mWalkRelease_bound hx.1 opt refs true (by simp)
    | stop t =>
      have eq := controlStep_stop hx.2
      subst t
      exact (StageBound.done (P := WalkNext L i) (x := .stop st)
        (h.weaken (Nat.le_succ i))).weaken (Nat.zero_le _)
  · exact (mWalkRelease_bound (h.state.weaken (Nat.le_succ i)) opt refs false
      (fun _ => h.live)).weaken (Nat.le_add_left ..)

theorem walkWith_cons (L : Limits) (opt : DecodeOptions) (inp : Input)
    (n : Node) (ns : List Node) (i : Nat) (st : State) :
    walkWith fast L opt inp (n :: ns) i st = (walkNode L opt inp st i n >>= fun
      | .stop t => .ok t
      | .cont t => walkWith fast L opt inp ns (i+1) t) := by
  rw [walkWith,walkNode]
  split
  · cases Control.step L opt inp st i n with
    | error => rfl
    | ok x =>
      cases x with
      | stop => rfl
      | cont t =>
        let u := releaseReferred opt t n
        cases guard : L.check .retainedBytes (u.retained + u.buffered) .page n.seg.dataStart <;>
          simp only [walkRelease,← show u = releaseReferred opt t n from rfl,guard,
            bind,Except.bind,ite_true] <;> rfl
  · rfl

/-- A prefix actually consumed before another segment could start.
The transition uses production calls, with no meter assumptions. -/
inductive WalkPrefix (L : Limits) (opt : DecodeOptions) (inp : Input) :
    List Node → State → Prop
  | start : WalkPrefix L opt inp [] {}
  | advance {ns : List Node} {s u : State} {node : Node} :
      WalkPrefix L opt inp ns s → walkNode L opt inp s ns.length node = .ok (.cont u) →
      WalkPrefix L opt inp (ns ++ [node]) u

theorem WalkPrefix.inv {ns : List Node} (p : WalkPrefix L opt inp ns st)
    (count : ns.length ≤ L.maxSegments) (refs : ∀ n ∈ ns, n.refs.length ≤ L.maxReferredSegments) :
    WalkInv L ns.length st := by
  induction p with
  | start => exact WalkInv.empty _
  | @advance ns s u n _ ok ih =>
    simp only [List.length_append,List.length_singleton] at count ⊢
    have le : ns.length ≤ L.maxSegments := by omega
    have h := ih le (fun n hn => refs n (List.mem_append_left _ hn))
    have b := mWalkNode_bound h opt (refs n (by simp)) le (Nat.le_refl (inputBytes inp))
    exact b.post _ ok

def meterWalk (L : Limits) (opt : DecodeOptions) (inp : Input) :
    List Node → Nat → State → StepMeter State
  | [], _, st => (.done st : StepMeter State).charge 1 0
  | n :: ns, i, st =>
    (mWalkNode L opt inp st i n).bind fun
      | .stop t => .done t
      | .cont t => meterWalk L opt inp ns (i+1) t

theorem meterWalk_bound {ns : List Node} (h : WalkInv L i st) (opt : DecodeOptions)
    (count : i + ns.length ≤ L.maxSegments) (refs : ∀ n ∈ ns, n.refs.length ≤ L.maxReferredSegments)
    (size : inputBytes inp ≤ bytes) :
    StageBound (meterWalk L opt inp ns i st) (walkWith fast L opt inp ns i st)
      (ns.length * walkNodeBudget L bytes + 1) (WalkInv L (i + ns.length)) := by
  induction ns generalizing i st with
  | nil =>
    simp only [List.length_nil,Nat.zero_mul,Nat.add_zero,meterWalk,walkWith]
    exact (StageBound.done h).charge (Nat.le_refl 1)
  | cons n ns ih =>
    simp only [List.length_cons,Nat.succ_mul,meterWalk,walkWith_cons] at count ⊢
    rw [show ns.length * walkNodeBudget L bytes + walkNodeBudget L bytes + 1 =
      walkNodeBudget L bytes + (ns.length * walkNodeBudget L bytes + 1) by omega]
    apply (mWalkNode_bound h opt (refs n (by simp)) (by omega) size).bind
    intro x hx
    cases x with
    | stop t =>
      change WalkInv L (i+1) t at hx
      exact (StageBound.done (hx.weaken (by omega))).weaken (Nat.zero_le _)
    | cont t =>
      rw [show i + (ns.length + 1) = i + 1 + ns.length by omega]
      exact ih hx (by omega) (fun y hy => refs y (List.mem_cons_of_mem _ hy))

theorem GraphFits.walkRefs (graph : GraphFits L g) :
    ∀ n ∈ g.nodes.toList, n.refs.length ≤ L.maxReferredSegments := by
  intro n mem
  obtain ⟨header,eq⟩ := graph.headers n (by simpa using mem)
  exact Nat.le_trans (Nat.le_of_eq eq) header.1

/-- The true sums over the store and page map fit together at every
reached boundary, even if a later node fails. -/
theorem GraphFits.prefixLive (graph : GraphFits L g) {ns : List Node}
    (pre : List.IsPrefix ns g.nodes.toList) (p : WalkPrefix L opt inp ns st) :
    storeBytes st + bufferBytes st ≤ L.maxRetainedBytes := by
  apply WalkInv.actual (i := ns.length)
  exact p.inv (Nat.le_trans pre.length_le (by simpa using graph.nodes))
    (fun n hn => graph.walkRefs n (pre.subset hn))

/-- Charge the entire array conversion even when walking stops at the first node. -/
def mWalkGraph (L : Limits) (opt : DecodeOptions) (inp : Input) (g : Structure) :
    StepMeter State :=
  (meterWalk L opt inp g.nodes.toList 0 {}).charge g.nodes.size g.nodes.size

def walkGraphBudget (L : Limits) (bytes : Nat) : Nat :=
  L.maxSegments + L.maxSegments + (L.maxSegments * walkNodeBudget L bytes + 1)

theorem mWalkGraph_bound (graph : GraphFits L g) (opt : DecodeOptions)
    (size : inputBytes inp ≤ bytes) :
    StageBound (mWalkGraph L opt inp g) (walkWith fast L opt inp g.nodes.toList 0 {})
      (walkGraphBudget L bytes) (WalkInv L L.maxSegments) := by
  have count : 0 + g.nodes.toList.length ≤ L.maxSegments := by simpa using graph.nodes
  have b := meterWalk_bound (WalkInv.empty L) opt count graph.walkRefs size
  unfold mWalkGraph walkGraphBudget
  apply StageBound.charge _ (Nat.add_le_add graph.nodes graph.nodes)
  exact (b.imp (fun _ h => h.weaken count)).weaken
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by simpa using graph.nodes)) 1)

end JBIG2.Resources
