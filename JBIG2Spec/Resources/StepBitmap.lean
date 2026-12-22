import JBIG2Spec.Resources.Step
import JBIG2Spec.Resources.GenericSegment

/-!
# Generic and refinement branches of Control.step

These meters start after dataReader, under the segment-adjusted limits.
The refinement path charges the page-area copy only when preparation
succeeds, then checks dimensions before context initialization. Consumption
of a stored intermediate bitmap happens only after successful decoding.
-/

namespace JBIG2.Resources

open Control

variable {L : Limits} {i : Nat} {st : State}

def mGeneric (L : Limits) (r : Reader) (unknown : Bool) :
    StepMeter (RegionInfo × Bitmap) :=
  let m := meterGenericSegment L r unknown
  ⟨m.out,m.work,m.cells + m.bytes + m.contexts⟩

def genericCap (L : Limits) (bytes : Nat) :=
  genericSegmentWork L bytes + (44 + maxPacked L + 65536)

theorem mGeneric_bound (L : Limits) (r : Reader) (unknown : Bool) :
    StageBound (mGeneric L r unknown) (decodeGenericSegment L r unknown)
      (genericCap L r.remaining) (RegionOK L) := by
  have h := meterGenericSegment_bound L r unknown (Nat.le_refl _)
  refine ⟨meterGenericSegment_eq ..,
    Nat.add_le_add h.steps (Nat.add_le_add (Nat.add_le_add h.slots h.bytes) h.contexts),?_⟩
  rintro ⟨ri,b⟩ ok
  exact h.post ri b ((meterGenericSegment_eq ..).trans ok)

def mImmediateGeneric (L : Limits) (opt : DecodeOptions) (st : State)
    (n : Node) (r : Reader) : StepMeter Next :=
  (mOpen st n).bind fun ps =>
  (mGeneric L r n.seg.header.dataLength.isNone).bind fun (ri,b) =>
    mPlace L st n ps ri b opt.lenientOp

def immediateGenericCap : BranchBudget :=
  fun L _ bytes => 1 + (genericCap L bytes + (pageCap L + 3))

theorem StateInv.immediateGeneric (h : StateInv L i st) (opt : DecodeOptions)
    (n : Node) (r : Reader) :
    BranchBound L i (mImmediateGeneric L opt st n r)
      (do
        let ps ← openPage st n
        let (ri,b) ← decodeGenericSegment L r n.seg.header.dataLength.isNone
        let t ← ps.placeRegion ri b n.seg.dataStart opt.lenientOp
        pure (.cont (← Control.updatePage L st n t n.seg.dataStart)))
      (immediateGenericCap L i r.remaining) := by
  apply (h.mOpen n).bind
  intro ps valid
  apply (mGeneric_bound ..).bind
  rintro ⟨ri,b⟩ _
  exact h.mPlace n valid ri b opt.lenientOp

def mIntermediateGeneric (L : Limits) (opt : DecodeOptions) (st : State)
    (i : Nat) (n : Node) (r : Reader) : StepMeter Next :=
  (mOpen st n).bind fun _ =>
  (mGeneric L r n.seg.header.dataLength.isNone).bind fun (ri,b) =>
    mPut L opt st i n (.region ri b)

def intermediateGenericCap : BranchBudget :=
  fun L _ bytes => 1 + (genericCap L bytes + putCap L)

theorem StateInv.intermediateGeneric (h : StateInv L i st) (opt : DecodeOptions)
    (n : Node) (r : Reader) :
    BranchBound L i (mIntermediateGeneric L opt st i n r)
      (do
        let _ ← openPage st n
        let (ri,b) ← decodeGenericSegment L r n.seg.header.dataLength.isNone
        pure (.cont (← st.put L i (pageOf n) (.region ri b) (keeps opt n) n.seg.dataStart)))
      (intermediateGenericCap L i r.remaining) := by
  apply (h.mOpen n).bind
  intro _ _
  apply (mGeneric_bound ..).bind
  rintro ⟨ri,b⟩ valid
  exact h.mPut opt n valid

/-- Preparation borrows the referred bitmap or constructs the checked
page area. On the page path include both clipped combinations when used. -/
def mPrepareRefine (L : Limits) (o : Nat) (ri : RegionInfo) (ref : RefineReference)
    (lenient : Bool) : StepMeter (Bitmap × Int × Int) :=
  let result := refinePrepare L o ri ref lenient
  match result,ref with
  | .ok _,.page page fill =>
    let m := meteredArea page ri fill
    ⟨result,2 + m.allocated + m.rows + m.updates,m.allocated⟩
  | _,_ => ⟨result,2,0⟩

def prepareRefineCap (L : Limits) := 2 + 6 * maxPacked L + 2 * L.maxPageSide

theorem mPrepareRefine_bound (L : Limits) (o : Nat) (ri : RegionInfo)
    (ref : RefineReference) (lenient : Bool) (ready : RefineReady L ref) :
    StageBound (mPrepareRefine L o ri ref lenient) (refinePrepare L o ri ref lenient)
      (prepareRefineCap L) (fun x => Fits L x.1) := by
  unfold mPrepareRefine prepareRefineCap
  cases result : refinePrepare L o ri ref lenient with
  | error =>
    exact ⟨rfl,by dsimp only; omega,fun _ ok => by cases ok⟩
  | ok triple =>
    obtain ⟨b,dx,dy⟩ := triple
    have h := refine_prepare_ok result
    cases ref with
    | region rri stored =>
      change b = stored at h
      subst b
      change StoredOK L (.region rri stored) at ready
      exact ⟨rfl,by dsimp only; omega,fun _ eq => by cases eq; exact ready.2.2⟩
    | page page fill =>
      obtain ⟨_,_,fit,a,row,update⟩ := h
      exact ⟨rfl,by dsimp only; omega,fun _ eq => by cases eq; exact fit⟩

/-- Two validation passes with at most 13 offsets each, two nominal
comparisons, the actual context initialization, packed fill, row and pixel
ticks, and up to 13 context and 9 typical-prediction visits per pixel. -/
def mRefineEntropy (L : Limits) (hd : RefineRegionHeader) (ref : Bitmap) (dx dy : Int)
    (r : Reader) : StepMeter (Bitmap × MQ.Dec) :=
  let p := Refine.Params.ofHeader hd ref dx dy
  match checkBitmapSize L p.width p.height .refine r.pos with
  | .error e => ⟨.error e,1,0⟩
  | .ok () =>
    let d := refineStart p r
    let base := 1 + 2*(1+2+13) + d.cx.size
    match Refine.validate p with
    | none =>
      ⟨.error (.malformed .refine r.pos p.grTemplate 1),base,d.cx.size⟩
    | some (t,offs) =>
      let a := Bitmap.alloc p.width p.height false
      let m := meteredRefine t.sltpContext offs (Refine.shapeOf offs) p.reference p.refDX p.refDY
        p.tpgron p.width p.height 0 false a d
      let visits := p.width * p.height * (offs.region.length + offs.reference.length + 9)
      ⟨.ok m.2,base + 2*(13+1) + a.data.size + m.1 + visits,
        d.cx.size + 26 + a.data.size⟩

def refineEntropyCap (L : Limits) :=
  1 + 2*(1+2+13) + 8192 + 2*(13+1) + maxPacked L +
    (L.maxPageArea + L.maxPageSide) + L.maxPageArea*22 + (8192 + 26 + maxPacked L)

theorem mRefineEntropy_eq (L : Limits) (hd : RefineRegionHeader) (ref : Bitmap) (dx dy : Int)
    (r : Reader) :
    (mRefineEntropy L hd ref dx dy r).out = Refine.decodeRegion L hd ref dx dy r := by
  let p := Refine.Params.ofHeader hd ref dx dy
  simp only [mRefineEntropy,Refine.decodeRegion,Refine.decode,bind,Except.bind]
  cases checkBitmapSize L p.width p.height .refine r.pos with
  | error => rfl
  | ok =>
    dsimp only
    cases Refine.validate p with
    | none => rfl
    | some pair =>
      obtain ⟨t,offs⟩ := pair
      dsimp only
      rw [(meteredRefine_eq ..).1]
      rfl

theorem mRefineEntropy_bound (L : Limits) (hd : RefineRegionHeader) (ref : Bitmap) (dx dy : Int)
    (r : Reader) :
    StageBound (mRefineEntropy L hd ref dx dy r) (Refine.decodeRegion L hd ref dx dy r)
      (refineEntropyCap L) (fun x => RegionOK L (hd.region,x.1)) := by
  refine ⟨mRefineEntropy_eq .., ?_, ?_⟩
  · let p := Refine.Params.ofHeader hd ref dx dy
    have cx : (refineStart p r).cx.size ≤ 8192 := by
      rw [refineStart,ofReader_fresh_size]
      exact refine_context_count p
    unfold mRefineEntropy refineEntropyCap
    dsimp only
    split
    · dsimp only; omega
    rename_i checked
    have d : Dims L p.width p.height := check_ok.mp checked
    have bytes : (Bitmap.alloc p.width p.height false).data.size ≤ maxPacked L :=
      Nat.le_trans (Nat.le_of_eq (d.alloc false).2.2.1) d.bytes
    have ticks := d.ticks.1
    split
    · unfold p at cx
      dsimp only; omega
    rename_i t offs valid
    obtain ⟨_,_,count,bits⟩ := refine_offsets valid
    have visits : p.width * p.height * (offs.region.length + offs.reference.length + 9) ≤
        L.maxPageArea*22 := Nat.mul_le_mul d.2.2 (by omega)
    dsimp only
    rw [(meteredRefine_eq ..).2.1]
    unfold p at ticks cx bytes visits
    omega
  · rintro ⟨b,d⟩ ok
    obtain ⟨dims,run,fit,_⟩ := refine_region_ok ok
    obtain ⟨w,h,_⟩ := refine_fits dims run
    exact ⟨w,h,fit⟩

def mRefineSegment (L : Limits) (data : Reader) (ref : RefineReference) (lenient : Bool) :
    StepMeter (RegionInfo × Bitmap) :=
  let m := meteredRefineHeader data
  StepMeter.bind ⟨m.out,m.steps,m.cells⟩ fun (hd,r) =>
    (mPrepareRefine L data.pos hd.region ref lenient).bind fun (b,dx,dy) =>
      (mRefineEntropy L hd b dx dy r).map fun x => (hd.region,x.1)

def refineSegmentCap (L : Limits) := 8 + (prepareRefineCap L + refineEntropyCap L)

theorem mRefineSegment_bound (L : Limits) (data : Reader) (ref : RefineReference)
    (lenient : Bool) (ready : RefineReady L ref) :
    StageBound (mRefineSegment L data ref lenient) (decodeRefineSegment L data ref lenient)
      (refineSegmentCap L) (RegionOK L) := by
  obtain ⟨eq,w,c⟩ := refineHeader_bound data
  let m := meteredRefineHeader data
  have head : StageBound ⟨m.out,m.steps,m.cells⟩ (parseRefineRegionHeader data) 8
      (fun _ => True) := ⟨eq,Nat.add_le_add w c,fun _ _ => trivial⟩
  rw [refine_segment_eq]
  apply head.bind
  rintro ⟨hd,r⟩ _
  apply (mPrepareRefine_bound L data.pos hd.region ref lenient ready).bind
  rintro ⟨b,dx,dy⟩ _
  exact (mRefineEntropy_bound L hd b dx dy r).map (f := fun x => (hd.region,x.1))
    (fun _ valid => valid)

def mRefinement (L : Limits) (opt : DecodeOptions) (st : State) (i : Nat)
    (n : Node) (r : Reader) : StepMeter Next :=
  (mOpen st n).bind fun ps =>
    (mRefine st n ps).bind fun ref =>
      (mRefineSegment L r ref opt.lenientRefine).bind (mRefined L opt st i n ps)

def refinementCap : BranchBudget :=
  fun L _ _ => 1 + (3 + (refineSegmentCap L + ((1 + (2 + storedBudget L)) + regionCap L)))

theorem StateInv.refinementBranch (h : StateInv L i st) (opt : DecodeOptions)
    (n : Node) (r : Reader) :
    BranchBound L i (mRefinement L opt st i n r)
      (do
        let ps ← openPage st n
        let ref ← refineReference st n ps.bitmap (ps.unknownHeight && ps.defaultPixel)
        let (ri,b) ← decodeRefineSegment L r ref opt.lenientRefine
        let t := match n.refs with
          | j :: _ => st.release j
          | [] => st
        if n.type == .intermediateRefine then
          pure (.cont (← t.put L i (pageOf n) (.region ri b) (keeps opt n) n.seg.dataStart))
        else
          let u ← ps.placeRegion ri b n.seg.dataStart (opt.lenientOp || n.refs.isEmpty)
          pure (.cont (← Control.updatePage L t n u n.seg.dataStart)))
      (refinementCap L i r.remaining) := by
  apply (h.mOpen n).bind
  intro ps valid
  apply (h.mRefine n valid).bind
  intro ref ready
  apply (mRefineSegment_bound L r ref opt.lenientRefine ready).bind
  rintro ⟨ri,b⟩ ok
  have hfinal := h.mRefined opt n valid ok
  dsimp only [consumed] at hfinal ⊢
  cases eq : n.refs <;> rw [eq] at hfinal <;> exact hfinal

end JBIG2.Resources
