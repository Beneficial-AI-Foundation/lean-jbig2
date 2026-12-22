import JBIG2Spec.Resources.StepBitmap
import JBIG2Spec.Resources.StepSymbol
import JBIG2Spec.Resources.StepHalftone
import JBIG2Spec.Resources.StepPage

/-!
# Resource bound for the production control step

Dispatch by the segment type after obtaining the data reader. Budget the
halftone endpoint by the whole input, independently of the local payload
length. A finite maximum over all branches, possible node indices and
segment lengths supplies one bound through the first failure or return.
-/

namespace JBIG2.Resources

open Control

variable {L : Limits} {i count bytes : Nat} {st : State} {n : Node}

/-- Production branch after the reader and per-segment limit adjustment. -/
def controlBody (opt : DecodeOptions) (st : State) (i : Nat) (n : Node) (t : SegmentType)
    (L : Limits) (r : Reader) : Except Error Next :=
  match t with
  | .pageInfo => pageInfoBranch L st i n r
  | .immediateGeneric | .immediateLosslessGeneric => do
    let ps ← openPage st n
    let (ri,b) ← decodeGenericSegment L r n.seg.header.dataLength.isNone
    let ps ← ps.placeRegion ri b n.seg.dataStart opt.lenientOp
    pure (.cont (← updatePage L st n ps n.seg.dataStart))
  | .intermediateGeneric => do
    let _ ← openPage st n
    let (ri,b) ← decodeGenericSegment L r n.seg.header.dataLength.isNone
    pure (.cont (← st.put L i (pageOf n) (.region ri b) (keeps opt n) n.seg.dataStart))
  | .intermediateRefine | .immediateRefine | .immediateLosslessRefine => do
    let ps ← openPage st n
    let ref ← refineReference st n ps.bitmap (ps.unknownHeight && ps.defaultPixel)
    let (ri,b) ← decodeRefineSegment L r ref opt.lenientRefine
    let st := match n.refs with
      | j :: _ => st.release j
      | [] => st
    if n.type == .intermediateRefine then
      pure (.cont (← st.put L i (pageOf n) (.region ri b) (keeps opt n) n.seg.dataStart))
    else
      let ps ← ps.placeRegion ri b n.seg.dataStart (opt.lenientOp || n.refs.isEmpty)
      pure (.cont (← updatePage L st n ps n.seg.dataStart))
  | .symbolDict => symbolBranch L opt st i n r
  | .intermediateText | .immediateText | .immediateLosslessText => textBranch L opt st i n r
  | .patternDict => patternBranch L i st opt n r
  | .intermediateHalftone | .immediateHalftone | .immediateLosslessHalftone =>
    halftoneBranch L i st opt n r
  | .tables => tablesBranch L opt st i n r
  | .endOfStripe => stripeBranch L st n r
  | .endOfPage => endPageBranch L st n r
  | .endOfFile => endFileBranch st r
  | .profiles => profilesBranch st r
  | .extension => extensionBranch st r
  | other => unsupportedBranch n other

theorem controlBody_eq (L : Limits) (opt : DecodeOptions) (inp : Input) (st : State)
    (i : Nat) (n : Node) :
    Control.step L opt inp st i n =
      (do let r ← inp.dataReader n.seg
          controlBody opt st i n n.type (L.forSegment n.seg.dataLen) r) := by
  simp only [Control.step,fast,bind,Except.bind]
  cases inp.dataReader n.seg with
  | error => rfl
  | ok r =>
    simp only [controlBody,textBranch,halftoneBranch,fast,bind,Except.bind]
    cases eq : n.type <;> first | rfl | simp only [eq] <;> rfl

/-- Exactly one branch meter is run, with the type from the original node. -/
def meterControlBody (opt : DecodeOptions) (st : State) (i : Nat) (n : Node) (t : SegmentType)
    (L : Limits) (r : Reader) : StepMeter Next :=
  match t with
  | .pageInfo => mPageInfoBranch L st i n r
  | .immediateGeneric | .immediateLosslessGeneric => mImmediateGeneric L opt st n r
  | .intermediateGeneric => mIntermediateGeneric L opt st i n r
  | .intermediateRefine | .immediateRefine | .immediateLosslessRefine =>
    mRefinement L opt st i n r
  | .symbolDict => mSymbolBranch L opt st i n r
  | .intermediateText | .immediateText | .immediateLosslessText => mTextBranch L opt st i n r
  | .patternDict => mPatternBranch L i st opt n r
  | .intermediateHalftone | .immediateHalftone | .immediateLosslessHalftone =>
    mHalftoneBranch L i st opt n r
  | .tables => mTablesBranch L opt st i n r
  | .endOfStripe => mStripeBranch L st n r
  | .endOfPage => mEndPageBranch L st n r
  | .endOfFile => mEndFileBranch st r
  | .profiles => mProfilesBranch st r
  | .extension => mExtensionBranch st r
  | other => mUnsupportedBranch n other

/-- The final reader position used by the halftone meter can exceed
the segment length. Bound it by the enclosing input's byte count. -/
def controlBodyCap (bytes : Nat) : BranchBudget := fun L i len =>
  [pageInfoCap L i len, immediateGenericCap L i len, intermediateGenericCap L i len,
   refinementCap L i len, symbolBranchBudget L i len, textBranchBudget L i len,
   patternBranchBudget L i len, prefixCap (halftoneBranchBudget L i) bytes,
   tablesBranchBudget L i len, stripeCap L i len, endPageCap L i len, endFileCap L i len,
   profilesCap L i len, extensionCap L i len, unsupportedCap L i len].foldr max 0

private theorem memberCap {x : Nat} {xs : List Nat} (mem : x ∈ xs) :
    x ≤ xs.foldr max 0 := by
  induction xs with
  | nil => cases mem
  | cons y ys ih =>
    rcases List.mem_cons.mp mem with eq | tail
    · subst x; exact Nat.le_max_left ..
    · exact Nat.le_trans (ih tail) (Nat.le_max_right ..)

theorem meterControlBody_bound (h : StateInv L i st) (opt : DecodeOptions)
    (refs : n.refs.length ≤ L.maxReferredSegments) (t : SegmentType)
    (r : Reader) (stop : r.stop ≤ bytes) :
    BranchBound L i (meterControlBody opt st i n t L r) (controlBody opt st i n t L r)
      (controlBodyCap bytes L i r.remaining) := by
  have half := (h.mHalftoneBranch opt n r).weaken
    (prefixCap_le (halftoneBranchBudget L i) stop)
  unfold controlBodyCap
  cases t
  case' pageInfo => apply (h.mPageInfoBranch n r).weaken
  case' immediateGeneric | immediateLosslessGeneric => apply (h.immediateGeneric opt n r).weaken
  case' intermediateGeneric => apply (h.intermediateGeneric opt n r).weaken
  case' intermediateRefine | immediateRefine | immediateLosslessRefine =>
    apply (h.refinementBranch opt n r).weaken
  case' symbolDict => apply (h.mSymbolBranch opt r refs).weaken
  case' intermediateText | immediateText | immediateLosslessText =>
    apply (h.mTextBranch opt r refs).weaken
  case' patternDict => apply (h.mPatternBranch opt n r).weaken
  case' intermediateHalftone | immediateHalftone | immediateLosslessHalftone => apply half.weaken
  case' tables => apply (h.mTablesBranch opt n r).weaken
  case' endOfStripe => apply (h.mStripeBranch n r).weaken
  case' endOfPage => apply (h.mEndPageBranch n r).weaken
  case' endOfFile => apply (h.mEndFileBranch r).weaken
  case' profiles => apply (h.mProfilesBranch r).weaken
  case' extension => apply (h.mExtensionBranch r).weaken
  case' colourPalette => apply (mUnsupportedBranch_bound L i n .colourPalette r).weaken
  case' reserved code => apply (mUnsupportedBranch_bound L i n (.reserved code) r).weaken
  all_goals
    apply memberCap
    simp

def meterControlStep (L : Limits) (opt : DecodeOptions) (inp : Input) (st : State)
    (i : Nat) (n : Node) : StepMeter Next :=
  mDispatch L inp n (meterControlBody opt st i n n.type)

/-- Uniform cost for one node, including reader creation and dispatch. -/
def controlStepBudget (L : Limits) (count bytes : Nat) : Nat :=
  dispatchBudget (controlBodyCap bytes) L count bytes

/-- A failed data reader never enters a branch, independently of state,
node count or reference validity. -/
theorem meterControlStep_readerError (L : Limits) (opt : DecodeOptions) (inp : Input)
    (st : State) (i : Nat) (n : Node) {e : Error} (err : inp.dataReader n.seg = .error e) :
    let m := meterControlStep L opt inp st i n
    m.out = .error e ∧ m.work ≤ 3 ∧ m.alloc = 0 ∧ Control.step L opt inp st i n = .error e := by
  have data := mData_bound inp n
  have cost := data.cost
  rw [controlBody_eq, err]
  simp only [meterControlStep,mDispatch,StepMeter.charge,StepMeter.bind,data.eq,err]
  have empty : (mData inp n).alloc = 0 := by unfold mData; split <;> rfl
  exact ⟨trivial,by omega,by omega,rfl⟩

/-- Exact production result and cost through the first failure. Every
returned state satisfies the invariant at the following index. The walk
supplies the validated reference count and its chosen index and input caps. -/
theorem meterControlStep_bound (h : StateInv L i st) (opt : DecodeOptions) (inp : Input)
    (refs : n.refs.length ≤ L.maxReferredSegments)
    (idx : i ≤ count) (size : inputBytes inp ≤ bytes) :
    BranchBound L i (meterControlStep L opt inp st i n) (Control.step L opt inp st i n)
      (controlStepBudget L count bytes) := by
  rw [controlBody_eq]
  apply mDispatch_bound h inp n idx size
  intro r data active
  exact meterControlBody_bound active opt refs n.type r
    (Nat.le_trans r.stop_le (Nat.le_trans data.size size))

/-- Direct walk interface under the global node cap, using the sum of
main and globals lengths as the endpoint cap. -/
theorem StateInv.controlStep (h : StateInv L i st) (opt : DecodeOptions) (inp : Input)
    (refs : n.refs.length ≤ L.maxReferredSegments) (idx : i ≤ L.maxSegments) :
    let m := meterControlStep L opt inp st i n
    m.out = Control.step L opt inp st i n ∧
    m.work + m.alloc ≤ controlStepBudget L L.maxSegments (inputBytes inp) ∧
    (∀ t, m.out = .ok (.cont t) → StateInv L (i+1) t) ∧
    (∀ t, m.out = .ok (.stop t) → StateInv L (i+1) t) := by
  have b := meterControlStep_bound h opt inp refs idx (Nat.le_refl _)
  exact ⟨b.eq,b.cost,(fun t ok => b.post (.cont t) (b.eq.symm.trans ok)),
    fun t ok => b.post (.stop t) (b.eq.symm.trans ok)⟩

/-- Erasure needs no global index or input-length hypothesis. -/
theorem meterControlStep_eq (h : StateInv L i st) (opt : DecodeOptions) (inp : Input)
    (refs : n.refs.length ≤ L.maxReferredSegments) :
    (meterControlStep L opt inp st i n).out = Control.step L opt inp st i n :=
  (meterControlStep_bound h opt inp refs (Nat.le_refl _) (Nat.le_refl _)).eq

end JBIG2.Resources
