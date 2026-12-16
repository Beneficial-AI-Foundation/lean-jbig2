import JBIG2Spec.Resources.State

/-!
# Composition interface for the fast control step

Keep work and cumulative logical allocation (bytes and array/list slots)
separate in the meter. Their sum fits one scalar budget. The intermediate
state invariant bounds live payloads independently. Bind runs the next
meter only on success. A failure pays the first stage and all earlier
stages, with the production diagnostic unchanged.
-/

namespace JBIG2.Resources

open Control

variable {α β : Type}

/-- One stage, or a composition of stages. -/
structure StepMeter (α : Type) where
  out : Except Error α
  work : Nat
  alloc : Nat

def StepMeter.bind (m : StepMeter α) (f : α → StepMeter β) : StepMeter β :=
  match m.out with
  | .error e => ⟨.error e,m.work,m.alloc⟩
  | .ok x =>
    let z := f x
    ⟨z.out,m.work + z.work,m.alloc + z.alloc⟩

def StepMeter.map (m : StepMeter α) (f : α → β) : StepMeter β :=
  ⟨m.out.map f,m.work,m.alloc⟩

def StepMeter.done (x : α) : StepMeter α := ⟨.ok x,0,0⟩

def StepMeter.reject (e : Error) : StepMeter α := ⟨.error e,1,0⟩

/-- A dispatch or other work independent of the next result. -/
def StepMeter.charge (m : StepMeter α) (w a : Nat) : StepMeter α :=
  ⟨m.out,w + m.work,a + m.alloc⟩

structure StageBound (m : StepMeter α) (r : Except Error α) (cap : Nat)
    (P : α → Prop) : Prop where
  eq : m.out = r
  cost : m.work + m.alloc ≤ cap
  post : ∀ x, r = .ok x → P x

variable {m : StepMeter α} {r : Except Error α} {cap budget : Nat}
  {P : α → Prop} {Q : β → Prop}

theorem StageBound.done {x : α} (hx : P x) :
    StageBound (.done x) (.ok x) 0 P :=
  ⟨rfl,Nat.le_refl _,fun _ eq => by cases eq; exact hx⟩

theorem StageBound.reject (e : Error) (P : α → Prop) :
    StageBound (.reject e) (.error e) 1 P :=
  ⟨rfl,Nat.le_refl _,fun _ eq => by cases eq⟩

theorem StageBound.weaken (h : StageBound m r cap P) (le : cap ≤ budget) :
    StageBound m r budget P := ⟨h.eq,Nat.le_trans h.cost le,h.post⟩

theorem StageBound.imp (h : StageBound m r cap P) {R : α → Prop} (f : ∀ x, P x → R x) :
    StageBound m r cap R := ⟨h.eq,h.cost,fun x ok => f x (h.post x ok)⟩

theorem StageBound.charge (h : StageBound m r cap P) {w a n : Nat} (le : w + a ≤ n) :
    StageBound (m.charge w a) r (n + cap) P :=
  ⟨h.eq,by have := h.cost; dsimp only [StepMeter.charge]; omega,h.post⟩

theorem StageBound.bind (h : StageBound m r cap P)
    {f : α → StepMeter β} {g : α → Except Error β}
    (next : ∀ x, P x → StageBound (f x) (g x) budget Q) :
    StageBound (m.bind f) (r >>= g) (cap + budget) Q := by
  obtain ⟨eq,cost,post⟩ := h
  simp only [StepMeter.bind,eq,Bind.bind,Except.bind]
  cases er : r with
  | error => exact ⟨rfl,Nat.le_trans cost (Nat.le_add_right ..),fun _ z => by cases z⟩
  | ok x =>
    obtain ⟨e,c,p⟩ := next x (post x er)
    exact ⟨e,by dsimp only; omega,p⟩

theorem StageBound.map (h : StageBound m r cap P) {f : α → β} (post : ∀ x, P x → Q (f x)) :
    StageBound (m.map f) (do let x ← r; pure (f x)) cap Q := by
  obtain ⟨eq,cost,hp⟩ := h
  simp only [StepMeter.map,eq]
  cases er : r with
  | error => exact ⟨rfl,cost,fun _ z => by cases z⟩
  | ok x => exact ⟨rfl,cost,fun _ z => by cases z; exact post x (hp x er)⟩

/-- Either control result preserves bounded state at the new index. -/
def NextInv (L : Limits) (i : Nat) : Next → Prop
  | .cont st | .stop st => StateInv L (i+1) st

abbrev BranchBound (L : Limits) (i : Nat) (m : StepMeter Next) (r : Except Error Next)
    (cap : Nat) := StageBound m r cap (NextInv L i)

variable {L : Limits} {i : Nat} {st : State} {n : Node} {ps : PageState}

theorem StageBound.cont {m : StepMeter State} {r : Except Error State}
    (h : StageBound m r cap (StateInv L (i+1))) :
    BranchBound L i (m.map Next.cont) (do let t ← r; pure (.cont t)) cap :=
  h.map (fun _ ht => ht)

theorem BranchBound.forSegment {m : StepMeter Next} {r : Except Error Next} {len : Nat}
    (h : BranchBound (L.forSegment len) i m r cap) : BranchBound L i m r cap := by
  apply h.imp
  intro x hx
  cases x <;> exact (stateInv_forSegment L len _ _).mp hx

def inputBytes (inp : Input) := inp.main.size + inp.globals.size

structure StepData (inp : Input) (n : Node) (r : Reader) : Prop where
  start : r.pos = n.seg.dataStart
  stop : r.stop = n.seg.dataStart + n.seg.dataLen
  data : r.data = inp.buffer n.seg.source
  remaining : r.remaining = n.seg.dataLen
  fits : n.seg.Fits inp
  len : n.seg.dataLen ≤ inputBytes inp
  size : r.data.size ≤ inputBytes inp

/-- Skip and bounded subreader, both borrowing the input. A failed skip
does not attempt the second operation. -/
def mData (inp : Input) (n : Node) : StepMeter Reader :=
  match (Reader.ofByteArray (inp.buffer n.seg.source) .segment).skip n.seg.dataStart with
  | .error e => ⟨.error e,1,0⟩
  | .ok r => ⟨r.subReader n.seg.dataLen,2,0⟩

theorem mData_bound (inp : Input) (n : Node) :
    StageBound (mData inp n) (inp.dataReader n.seg) 2 (StepData inp n) := by
  simp only [mData,Input.dataReader]
  split <;> rename_i r eq <;> rw [eq]
  · exact ⟨rfl,show 1 ≤ 2 by decide,fun _ e => by cases e⟩
  refine ⟨rfl,Nat.le_refl _,?_⟩
  intro u ok
  simp only [Reader.skip,Reader.ofByteArray,Nat.zero_add] at eq
  split at eq <;> cases eq
  simp only [Reader.subReader,Reader.take] at ok
  by_cases fits : n.seg.dataStart + n.seg.dataLen ≤ (inp.buffer n.seg.source).size
  case neg => simp [fits] at ok
  simp only [fits,↓reduceDIte] at ok
  cases ok
  have size : (inp.buffer n.seg.source).size ≤ inputBytes inp := by
    cases n.seg.source <;> simp [Input.buffer,inputBytes]
  exact ⟨rfl,rfl,rfl,Nat.add_sub_cancel_left ..,fits,by omega,size⟩

/-- Budgets for a family of branches take the active limits, pre-step
node count and remaining payload length. -/
abbrev BranchBudget := Limits → Nat → Nat → Nat

/-- A finite maximum avoids assuming monotonicity of any individual
operation in the work cap or the segment length. -/
def prefixCap (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | n+1 => max (prefixCap f n) (f (n+1))

theorem prefixCap_le (f : Nat → Nat) {a n : Nat} (h : a ≤ n) : f a ≤ prefixCap f n := by
  induction n with
  | zero => have : a = 0 := by omega
            subst a
            exact Nat.le_refl _
  | succ n ih =>
    by_cases le : a ≤ n
    · exact Nat.le_trans (ih le) (Nat.le_max_left ..)
    · have : a = n+1 := by omega
      subst a
      exact Nat.le_max_right ..

def branchEnvelope (B : BranchBudget) (L : Limits) (count bytes : Nat) : Nat :=
  prefixCap (fun len => prefixCap (fun j => B (L.forSegment len) j len) count) bytes

theorem branchEnvelope_le (B : BranchBudget) (L : Limits) {count bytes len : Nat}
    (idx : i ≤ count) (size : len ≤ bytes) :
    B (L.forSegment len) i len ≤ branchEnvelope B L count bytes :=
  Nat.le_trans (prefixCap_le (fun j => B (L.forSegment len) j len) idx)
    (prefixCap_le (fun k => prefixCap (fun j => B (L.forSegment k) j k) count) size)

/-- The shared prefix of Control.step. The family budget is independent
of the reader's absolute position. -/
def mDispatch (L : Limits) (inp : Input) (n : Node)
    (body : Limits → Reader → StepMeter Next) : StepMeter Next :=
  ((mData inp n).bind (body (L.forSegment n.seg.dataLen))).charge 1 0

def dispatchBudget (B : BranchBudget) (L : Limits) (count bytes : Nat) : Nat :=
  1 + (2 + branchEnvelope B L count bytes)

theorem mDispatch_bound (h : StateInv L i st) (inp : Input) (n : Node)
    {count bytes : Nat} (idx : i ≤ count) (size : inputBytes inp ≤ bytes)
    {body : Limits → Reader → StepMeter Next} {spec : Limits → Reader → Except Error Next}
    {B : BranchBudget}
    (family : ∀ r, StepData inp n r → StateInv (L.forSegment n.seg.dataLen) i st →
      let l := L.forSegment n.seg.dataLen
      BranchBound l i (body l r) (spec l r) (B l i r.remaining)) :
    BranchBound L i (mDispatch L inp n body)
      (do let r ← inp.dataReader n.seg; spec (L.forSegment n.seg.dataLen) r)
      (dispatchBudget B L count bytes) := by
  refine StageBound.charge ?_ (Nat.le_refl 1)
  apply (mData_bound inp n).bind
  intro r data
  have b := family r data ((stateInv_forSegment ..).mpr h)
  dsimp only at b
  rw [data.remaining] at b
  exact (BranchBound.forSegment b).weaken
    (branchEnvelope_le B L idx (Nat.le_trans data.len size))

/-- One open-map lookup even when the page is missing. -/
def mOpen (st : State) (n : Node) : StepMeter PageState := ⟨openPage st n,1,0⟩

theorem StateInv.mOpen (h : StateInv L i st) (n : Node) :
    StageBound (Resources.mOpen st n) (openPage st n) 1 (PageInv L) :=
  ⟨rfl,Nat.le_refl _,fun _ ok => h.buffers.openPage ok⟩

def mInputs (st : State) (n : Node) : StepMeter (List Referred) :=
  let z := meterInputs st n
  ⟨z.out,z.work,z.cells⟩

def inputsCap (L : Limits) := 1 + 7 * L.maxReferredSegments

theorem StateInv.mInputs (h : StateInv L i st) (count : n.refs.length ≤ L.maxReferredSegments) :
    StageBound (Resources.mInputs st n) (referredInputs st n) (inputsCap L) (ReferredInputs L) := by
  obtain ⟨eq,_,cells,work⟩ := meterInputs_eq st n
  exact ⟨eq,by dsimp only [Resources.mInputs,inputsCap]; omega,fun _ ok => h.store.inputs count ok⟩

def mPatterns (st : State) (n : Node) : StepMeter PatternDictionary :=
  let z := meterPatternLookup st n
  ⟨z.2,z.1,0⟩

theorem StateInv.mPatterns (h : StateInv L i st) (n : Node) :
    StageBound (Resources.mPatterns st n) (referredPatterns st n) 3 (PatternBound L) :=
  ⟨(meterPatternLookup_eq ..).1,(meterPatternLookup_eq ..).2,fun _ ok => h.store.patterns ok⟩

def mRefine (st : State) (n : Node) (ps : PageState) : StepMeter RefineReference :=
  let z := meterRefineLookup st n ps.bitmap (ps.unknownHeight && ps.defaultPixel)
  ⟨z.2,z.1,0⟩

theorem StateInv.mRefine (h : StateInv L i st) (n : Node) (valid : PageInv L ps) :
    StageBound (Resources.mRefine st n ps)
      (refineReference st n ps.bitmap (ps.unknownHeight && ps.defaultPixel)) 3 (RefineReady L) :=
  ⟨(meterRefineLookup_eq ..).1,(meterRefineLookup_eq ..).2,
    fun _ ok => h.store.refinement (fun _ => valid.fits) ok⟩

def mConsume (st : State) (n : Node) : StepMeter State :=
  let z := meterConsume st n
  ⟨.ok z.2,z.1,0⟩

def consumed (st : State) (n : Node) : State :=
  match n.refs with
  | [] => st
  | j :: _ => st.release j

theorem StateInv.mConsume (h : StateInv L i st) (n : Node) :
    StageBound (Resources.mConsume st n) (.ok (consumed st n)) (1 + (2 + storedBudget L))
      (StateInv L i) := by
  obtain ⟨eq,cost,_,_⟩ := h.store.consume n
  exact ⟨congrArg Except.ok eq,cost,fun _ ok => by cases ok; exact h.consume n⟩

/-- One additional map slot on a kept result, conservatively including
replacement. Failed and skipped insertions allocate no slot. -/
def mPut (L : Limits) (opt : DecodeOptions) (st : State) (i : Nat) (n : Node)
    (s : Stored) : StepMeter Next :=
  let z := meterPut L st i (pageOf n) s (keeps opt n) n.seg.dataStart
  let a := match z.2 with | .error _ => 0 | .ok _ => (keeps opt n).toNat
  StepMeter.map ⟨z.2,z.1,a⟩ Next.cont

def putCap (L : Limits) := putBudget L + 1

theorem StateInv.mPut (h : StateInv L i st) (opt : DecodeOptions) (n : Node)
    {s : Stored} (valid : StoredOK L s) :
    BranchBound L i (Resources.mPut L opt st i n s)
      (do pure (.cont (← st.put L i (pageOf n) s (keeps opt n) n.seg.dataStart))) (putCap L) := by
  obtain ⟨eq,cost,_,post⟩ := h.meterPut valid i (pageOf n) (keeps opt n) n.seg.dataStart
  unfold Resources.mPut
  refine StageBound.cont ⟨eq,Nat.add_le_add cost ?_,?_⟩
  · dsimp only
    split
    · exact Nat.zero_le _
    · cases keeps opt n <;> decide
  · rw [← eq]
    exact post

/-- Updating an existing open page creates no new map entry. -/
def mUpdate (L : Limits) (st : State) (n : Node) (ps : PageState) : StepMeter Next :=
  let z := meterUpdatePage L st n ps n.seg.dataStart
  StepMeter.map ⟨z.2,z.1,0⟩ Next.cont

theorem StateInv.mUpdate (h : StateInv L i st) (n : Node) (valid : PageInv L ps) :
    BranchBound L i (Resources.mUpdate L st n ps)
      (do pure (.cont (← Control.updatePage L st n ps n.seg.dataStart))) 3 := by
  obtain ⟨eq,cost,_,post⟩ := h.meterUpdate valid n n.seg.dataStart
  unfold Resources.mUpdate
  refine StageBound.cont ⟨eq,cost,?_⟩
  rw [← eq]
  exact fun _ ok => (post _ ok).weaken (Nat.le_succ _)

def mPage (m : PageMeter PageState) : StepMeter PageState := ⟨m.out,m.work,m.bytes⟩

def pageCap (L : Limits) := pageWork L + maxPacked L

theorem PageBound.stage {z : PageMeter PageState} (bound : PageBound L ps z)
    {out : Except Error PageState} (eq : z.out = out) :
    StageBound (mPage z) out (pageCap L) (PageInv L) :=
  ⟨eq,Nat.add_le_add bound.work bound.bytes,
    fun t ok => (bound.post t (eq.trans ok)).valid⟩

def mPlace (L : Limits) (st : State) (n : Node) (ps : PageState) (ri : RegionInfo)
    (b : Bitmap) (lenient : Bool) : StepMeter Next :=
  (mPage (meterPagePlace ps ri b n.seg.dataStart lenient)).bind (mUpdate L st n)

theorem StateInv.mPlace (h : StateInv L i st) (n : Node) (valid : PageInv L ps)
    (ri : RegionInfo) (b : Bitmap) (lenient : Bool) :
    BranchBound L i (Resources.mPlace L st n ps ri b lenient)
      (do let t ← ps.placeRegion ri b n.seg.dataStart lenient
          pure (.cont (← Control.updatePage L st n t n.seg.dataStart))) (pageCap L + 3) := by
  apply ((pagePlace_bound valid ri b n.seg.dataStart lenient).stage (meterPagePlace_eq ..)).bind
  exact fun _ ht => h.mUpdate n ht

def mStripe (L : Limits) (st : State) (n : Node) (ps : PageState) (row : Nat) : StepMeter Next :=
  (mPage (meterPageStripe ps row n.seg.dataStart)).bind (mUpdate L st n)

theorem StateInv.mStripe (h : StateInv L i st) (n : Node) (valid : PageInv L ps) (row : Nat) :
    BranchBound L i (Resources.mStripe L st n ps row)
      (do let t ← ps.endOfStripe row n.seg.dataStart
          pure (.cont (← Control.updatePage L st n t n.seg.dataStart))) (pageCap L + 3) := by
  apply ((pageStripe_bound valid row n.seg.dataStart).stage (meterPageStripe_eq ..)).bind
  exact fun _ ht => h.mUpdate n ht

/-- Common postcondition when a decoded region can be retained. -/
def RegionOK (L : Limits) (x : RegionInfo × Bitmap) : Prop :=
  StoredOK L (.region x.1 x.2)

def regionCap (L : Limits) := max (putCap L) (pageCap L + 3)

def mRegion (L : Limits) (opt : DecodeOptions) (st : State) (i : Nat) (n : Node)
    (ps : PageState) (intermediate lenient : Bool) (x : RegionInfo × Bitmap) : StepMeter Next :=
  if intermediate then mPut L opt st i n (.region x.1 x.2)
  else mPlace L st n ps x.1 x.2 lenient

theorem StateInv.mRegion (h : StateInv L i st) (opt : DecodeOptions) (n : Node)
    (valid : PageInv L ps) (intermediate lenient : Bool) {x : RegionInfo × Bitmap}
    (result : RegionOK L x) :
    BranchBound L i (Resources.mRegion L opt st i n ps intermediate lenient x)
      (if intermediate then
        do pure (.cont (← st.put L i (pageOf n) (.region x.1 x.2) (keeps opt n) n.seg.dataStart))
       else do
        let t ← ps.placeRegion x.1 x.2 n.seg.dataStart lenient
        pure (.cont (← Control.updatePage L st n t n.seg.dataStart))) (regionCap L) := by
  cases intermediate
  · exact (h.mPlace n valid x.1 x.2 lenient).weaken (Nat.le_max_right ..)
  · exact (h.mPut opt n result).weaken (Nat.le_max_left ..)

/-- A refinement consumes its reference after decoding and before placement
or insertion. The consumption does not invalidate the page proof. -/
def mRefined (L : Limits) (opt : DecodeOptions) (st : State) (i : Nat) (n : Node)
    (ps : PageState) (x : RegionInfo × Bitmap) : StepMeter Next :=
  (mConsume st n).bind fun t =>
    mRegion L opt t i n ps (n.type == .intermediateRefine) (opt.lenientOp || n.refs.isEmpty) x

theorem StateInv.mRefined (h : StateInv L i st) (opt : DecodeOptions) (n : Node)
    (valid : PageInv L ps) {x : RegionInfo × Bitmap} (result : RegionOK L x) :
    BranchBound L i (Resources.mRefined L opt st i n ps x)
      (let t := consumed st n
       if n.type == .intermediateRefine then
         do pure (.cont (← t.put L i (pageOf n) (.region x.1 x.2) (keeps opt n) n.seg.dataStart))
       else do
         let u ← ps.placeRegion x.1 x.2 n.seg.dataStart (opt.lenientOp || n.refs.isEmpty)
         pure (.cont (← Control.updatePage L t n u n.seg.dataStart)))
      ((1 + (2 + storedBudget L)) + regionCap L) := by
  exact (h.mConsume n).bind (f := fun t => Resources.mRegion L opt t i n ps
    (n.type == .intermediateRefine) (opt.lenientOp || n.refs.isEmpty) x)
    (g := fun t => if n.type == .intermediateRefine then
        do pure (.cont (← t.put L i (pageOf n) (.region x.1 x.2) (keeps opt n) n.seg.dataStart))
      else do
        let u ← ps.placeRegion x.1 x.2 n.seg.dataStart (opt.lenientOp || n.refs.isEmpty)
        pure (.cont (← Control.updatePage L t n u n.seg.dataStart)))
    (fun _ ht => ht.mRegion opt n valid _ _ result)

end JBIG2.Resources
