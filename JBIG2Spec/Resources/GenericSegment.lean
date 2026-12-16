import JBIG2.GenericSegment
import JBIG2Spec.Resources.SegmentData
import JBIG2Spec.Resources.Generic
import JBIG2Spec.Resources.Mmr

/-!
# Generic segment decoding (Plan §4 S3, T.88 7.2.7 and 7.4.6)

Count the header, fixed checks and reader operations, the selected entropy
trace, packed initialization and arithmetic context scans. Reserve two
validation passes (context sizing and decoding) with at most sixteen offsets
each and four nominal shape comparisons. Reader slicing shares the input.
For unknown-length MMR the four-byte row count and two-byte delimiter are
both excluded before the mandatory EOFB check.
-/

namespace JBIG2.Resources

variable {L : Limits} {data r : Reader} {hd : GenericRegionHeader} {α : Type}

/-- Costs through completion or first failure. -/
structure GenericSegmentMeter where
  out : Except Error (RegionInfo × Bitmap)
  work : Nat
  cells : Nat
  bytes : Nat
  contexts : Nat

private def before (w c : Nat) (out : Except Error α) (next : α → GenericSegmentMeter) :
    GenericSegmentMeter :=
  match out with
  | .error e => ⟨.error e,w,c,0,0⟩
  | .ok x =>
    let m := next x
    {m with work := w+m.work, cells := c+m.cells}

private theorem before_eq (w c : Nat) (out : Except Error α) (next : α → GenericSegmentMeter) :
    (before w c out next).out = (do let x ← out; (next x).out) := by
  cases out <;> rfl

/-- Intrinsic bounds, independent of the caller's retained or page state. -/
structure GenericSegmentBound (L : Limits) (work cells : Nat) (m : GenericSegmentMeter) : Prop where
  steps : m.work ≤ work
  slots : m.cells ≤ cells
  bytes : m.bytes ≤ maxPacked L
  contexts : m.contexts ≤ 65536
  post : ∀ ri b, m.out = .ok (ri,b) →
    b.width = ri.width ∧ b.height = ri.height ∧ Fits L b

private theorem before_bound {w c w' c' W C : Nat} {x : Except Error α}
    {next : α → GenericSegmentMeter} (steps : w ≤ W) (cells : c ≤ C)
    (post : ∀ a, x = .ok a → GenericSegmentBound L w' c' (next a)) :
    GenericSegmentBound L (W+w') (C+c') (before w c x next) := by
  cases x with
  | error =>
    exact ⟨Nat.le_trans steps (Nat.le_add_right ..), Nat.le_trans cells (Nat.le_add_right ..),
      Nat.zero_le _, Nat.zero_le _, fun _ _ e => by cases e⟩
  | ok a =>
    have h := post a rfl
    exact ⟨Nat.add_le_add steps h.steps,Nat.add_le_add cells h.slots,h.bytes,h.contexts,h.post⟩

private def arith (L : Limits) (hd : GenericRegionHeader) (r : Reader) : GenericSegmentMeter :=
  let p := Generic.Params.ofHeader hd
  match checkBitmapSize L p.width p.height .generic r.pos with
  | .error e => ⟨.error e,1,0,0,0⟩
  | .ok () =>
    let d := genericStart p r
    let setup := 1 + 2*(1+hd.atPixels.length+16) + d.cx.size
    match Generic.validate p with
    | none => ⟨.error (.malformed .generic r.pos p.gbTemplate 1),setup,32,0,d.cx.size⟩
    | some (t,offs) =>
      let rows := meteredGeneric t.sltpContext offs (Generic.shapeOf offs) p.tpgdon p.skip
        p.width p.height 0 false (Bitmap.alloc p.width p.height false) d
      let image := packed p.width p.height
      ⟨.ok (hd.region,rows.2.1),
        setup + 4*(offs.length+1) + image + rows.1 + p.width*p.height*offs.length,
        32,image,d.cx.size⟩

private theorem arith_eq (L : Limits) (r : Reader) (flag : hd.flags.mmr = false) :
    (arith L hd r).out = (do
      let (b,_) ← Generic.decodeRegion L hd r
      pure (hd.region,b)) := by
  simp only [arith,Generic.decodeRegion,flag,Bool.false_eq_true,↓reduceIte,
    bind,Except.bind,pure,Except.pure,Generic.decode]
  cases checkBitmapSize L (Generic.Params.ofHeader hd).width
      (Generic.Params.ofHeader hd).height .generic r.pos with
  | error => rfl
  | ok =>
    cases Generic.validate (Generic.Params.ofHeader hd) with
    | none => rfl
    | some pair =>
      obtain ⟨t,offs⟩ := pair
      simp only [(meteredGeneric_eq ..).1]
      rfl

private def arithBudget (L : Limits) :=
  1 + 2*(1+12+16) + 65536 + 4*(16+1) + maxPacked L +
    (L.maxPageArea + L.maxPageSide) + L.maxPageArea * 16

private theorem arith_bound (L : Limits) (r : Reader) (ats : hd.atPixels.length ≤ 12) :
    GenericSegmentBound L (arithBudget L) 32 (arith L hd r) := by
  unfold arith
  dsimp only
  split
  · exact ⟨by dsimp only [arithBudget]; omega,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,
      fun _ _ e => by cases e⟩
  rename_i check
  let p := Generic.Params.ofHeader hd
  have dims : Dims L p.width p.height := check_ok.mp check
  have cx := (generic_start_size p r).2
  split
  · refine ⟨?_,Nat.le_refl _,Nat.zero_le _,cx,fun _ _ e => by cases e⟩
    dsimp only [arithBudget]
    unfold p at cx
    omega
  rename_i t offs valid
  obtain ⟨_,_,len,bits⟩ := generic_offsets valid
  have le : offs.length ≤ 16 := len ▸ bits
  obtain ⟨eq,steps⟩ := meteredGeneric_eq t.sltpContext offs (Generic.shapeOf offs)
    p.tpgdon p.skip p.width p.height 0 false (Bitmap.alloc p.width p.height false) (genericStart p r)
  have loops := Nat.le_trans steps dims.ticks.1
  have scans := Nat.le_trans (Nat.mul_le_mul_left (p.width*p.height) le) dims.ticks.2
  refine ⟨Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add ?_ cx) (Nat.mul_le_mul_left 4 (Nat.succ_le_succ le))) dims.bytes) loops)
    scans,Nat.le_refl _,dims.bytes,cx,?_⟩
  · omega
  intro ri b ok
  cases ok
  have dec : Generic.decode p (genericStart p r) = some
      (meteredGeneric t.sltpContext offs (Generic.shapeOf offs) p.tpgdon p.skip p.width
        p.height 0 false (Bitmap.alloc p.width p.height false) (genericStart p r)).2 := by
    unfold Generic.decode
    change Generic.validate p = _ at valid
    rw [valid,eq]
  obtain ⟨w,h,f,_⟩ := generic_fits dims dec
  exact ⟨w,h,f⟩

private def fax (required : Bool) (L : Limits) (ri : RegionInfo) (r : Reader) :
    GenericSegmentMeter :=
  let m := meteredMmr required L ri.width ri.height r
  let bytes := match checkBitmapSize L ri.width ri.height .mmr r.pos with
    | .error _ => 0
    | .ok _ => packed ri.width ri.height
  ⟨m.1.map (fun (b,_) => (ri,b)),m.2,0,bytes,0⟩

private theorem fax_bound (required : Bool) (L : Limits) (ri : RegionInfo) (r : Reader) :
    GenericSegmentBound L (mmrWork L r.remaining) 32 (fax required L ri r) := by
  obtain ⟨work,post⟩ := mmr_bound required L ri.width ri.height r
  refine ⟨work,Nat.zero_le _,?_,Nat.zero_le _,?_⟩
  · simp only [fax]
    split
    · exact Nat.zero_le _
    · rename_i ok
      exact (check_ok.mp ok).bytes
  intro info b ok
  simp only [fax,meteredMmr_eq,Except.map] at ok
  cases dec : (if required then Mmr.decodeTerminated else Mmr.decode) L ri.width ri.height r with
  | error => rw [dec] at ok; cases ok
  | ok pair =>
    obtain ⟨bm,s⟩ := pair
    rw [dec] at ok
    cases ok
    obtain ⟨w,h,f,_⟩ := post _ _ dec
    exact ⟨w,h,f⟩

private theorem mmr_mono (L : Limits) {a b : Nat} (le : a ≤ b) : mmrWork L a ≤ mmrWork L b := by
  have := Nat.mul_le_mul_left (500 + 2*L.maxPageSide) (Nat.mul_le_mul_left 8 le)
  unfold mmrWork
  omega

private def dispatch (L : Limits) (unknown : Bool) (hd : GenericRegionHeader) (r : Reader) :
    GenericSegmentMeter :=
  if hd.flags.mmr then
    before 1 0 (if unknown then r.subReader (r.remaining-2) else .ok r) (fax unknown L hd.region)
  else arith L hd r

private theorem dispatch_bound (L : Limits) (unknown : Bool) {bytes : Nat}
    (le : r.remaining ≤ bytes) (ats : hd.atPixels.length ≤ 12) :
    GenericSegmentBound L (1 + max (mmrWork L bytes) (arithBudget L)) (0+32)
      (dispatch L unknown hd r) := by
  unfold dispatch
  split
  · apply before_bound (Nat.le_refl _) (Nat.le_refl _)
    intro body ok
    have sub : body.remaining ≤ r.remaining := by
      split at ok
      · obtain ⟨pos,_,_,_,stop⟩ := Reader.subReader_spec ok
        unfold Reader.remaining
        omega
      · cases ok; exact Nat.le_refl _
    have h := fax_bound unknown L hd.region body
    exact ⟨Nat.le_trans h.steps (Nat.le_trans (mmr_mono L (Nat.le_trans sub le))
      (Nat.le_max_left ..)),h.slots,h.bytes,h.contexts,h.post⟩
  · have h := arith_bound L r ats
    exact ⟨Nat.le_trans h.steps (Nat.le_trans (Nat.le_max_right ..) (Nat.le_add_left ..)),
      h.slots,h.bytes,h.contexts,h.post⟩

private def prepare (unknown : Bool) (hd : GenericRegionHeader) (r : Reader) :
    Except Error (GenericRegionHeader × Reader) :=
  if unknown then do
    let (rows,coded) ← splitRowCount r
    if rows > hd.region.height then
      throw (Error.malformed r.stage coded.stop rows hd.region.height)
    pure ({hd with region := {hd.region with height := rows}},coded)
  else pure (hd,r)

private theorem split_bound {rows : Nat} {coded : Reader}
    (ok : splitRowCount r = .ok (rows,coded)) :
    coded.remaining = r.remaining - 4 := by
  simp only [splitRowCount,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · cases ok
  split at ok
  · cases ok
  rename_i s get
  obtain ⟨pos,stop,_⟩ := Reader.subReader_spec get
  split at ok
  · cases ok
  split at ok
  · cases ok
  cases ok
  rw [Reader.remaining,pos,stop,Nat.add_sub_cancel_left]

private theorem prepare_bound (unknown : Bool) {hd' : GenericRegionHeader} {coded : Reader}
    (parsed : parseGenericRegionHeader data = .ok (hd,r))
    (ok : prepare unknown hd r = .ok (hd',coded)) :
    coded.remaining ≤ data.remaining ∧ hd'.atPixels.length ≤ 12 := by
  have ats := generic_at_bound parsed
  have adv := (parseGenericRegionHeader_spec parsed).1
  have le : r.remaining ≤ data.remaining := by
    unfold Reader.remaining
    rw [adv.1,adv.2.1]; omega
  simp only [prepare,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · split at ok
    · cases ok
    rename_i pair eq
    obtain ⟨rows,s⟩ := pair
    split at ok
    · cases ok
    cases ok
    exact ⟨Nat.le_trans (Nat.le_of_eq (split_bound eq)) (Nat.le_trans (Nat.sub_le ..) le),ats⟩
  · cases ok
    exact ⟨le,ats⟩

/-- Charge the header, flag check and row-count preparation before
dispatch. The unknown-length path reserves the length test, two reader
operations, the four-byte scalar read and the height comparison. -/
def meterGenericSegment (L : Limits) (data : Reader) (unknown : Bool) : GenericSegmentMeter :=
  let head := meteredGenericHeader data
  before head.steps head.cells head.out fun (hd,r) =>
    before 1 0 (hd.flags.checkMMR data) fun _ =>
      before (if unknown then 5 else 1) 0 (prepare unknown hd r) fun (hd',coded) =>
        dispatch L unknown hd' coded

private theorem dispatch_eq (L : Limits) (unknown : Bool) (hd : GenericRegionHeader) (r : Reader) :
    (dispatch L unknown hd r).out =
      (if hd.flags.mmr then do
        let (b,_) ← if unknown then do
          let body ← r.subReader (r.remaining - 2)
          Mmr.decodeTerminated L hd.region.width hd.region.height body
        else Mmr.decode L hd.region.width hd.region.height r
        pure (hd.region,b)
      else do
        let (b,_) ← Generic.decodeRegion L hd r
        pure (hd.region,b)) := by
  unfold dispatch
  split
  · cases unknown with
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte,before,fax,meteredMmr_eq]
      rfl
    | true =>
      simp only [↓reduceIte,before_eq,fax,meteredMmr_eq,bind,Except.bind,pure,Except.pure]
      cases r.subReader (r.remaining-2) <;> rfl
  · rename_i flag
    exact arith_eq L r (by simpa using flag)

private theorem bind_if {β : Type} (P : Prop) [Decidable P] (x y : Except Error α)
    (f : α → Except Error β) : ((if P then x else y) >>= f) =
    (if P then x >>= f else y >>= f) := apply_ite (fun a => a >>= f) P x y

/-- Exact production result, including flags, row-count and entropy errors. -/
theorem meterGenericSegment_eq (L : Limits) (data : Reader) (unknown : Bool) :
    (meterGenericSegment L data unknown).out = decodeGenericSegment L data unknown := by
  simp only [meterGenericSegment,before_eq,(genericHeader_bound data).1,decodeGenericSegment,
    dispatch_eq,prepare,bind_if,bind_assoc]

/-- Uniform work budget in terms of the enclosing segment length. -/
def genericSegmentWork (L : Limits) (bytes : Nat) :=
  16 + (1 + (5 + (1 + max (mmrWork L bytes) (arithBudget L))))

/-- Every path fits the caller's slice. The cell count allows twelve
header ATs and two sixteen-offset validation results. -/
theorem meterGenericSegment_bound (L : Limits) (data : Reader) (unknown : Bool)
    {bytes : Nat} (le : data.remaining ≤ bytes) :
    GenericSegmentBound L (genericSegmentWork L bytes) 44 (meterGenericSegment L data unknown) := by
  obtain ⟨eq,w,c⟩ := genericHeader_bound data
  unfold genericSegmentWork meterGenericSegment
  apply before_bound (c' := 0+(0+(0+32))) w c
  rintro ⟨hd,r⟩ good
  have parsed := eq.symm.trans good
  apply before_bound (Nat.le_refl _) (Nat.le_refl _)
  intro _ _
  apply before_bound (W := 5) (by split <;> decide) (Nat.le_refl _)
  rintro ⟨hd',coded⟩ ok
  obtain ⟨small,ats⟩ := prepare_bound unknown parsed ok
  exact dispatch_bound L unknown (Nat.le_trans small le) ats

/-- The work cap used by the control layer changes neither the budget
nor the size guarantees of this segment. -/
theorem genericSegment_forSegment (L : Limits) (len : Nat) (data : Reader) (unknown : Bool)
    {bytes : Nat} (le : data.remaining ≤ bytes) :
    GenericSegmentBound L (genericSegmentWork L bytes) 44
      (meterGenericSegment (L.forSegment len) data unknown) := by
  have h := meterGenericSegment_bound (L.forSegment len) data unknown le
  exact ⟨h.steps,h.slots,h.bytes,h.contexts,h.post⟩

/-- A generic result fits intermediate storage or immediate placement,
with its actual row count reflected in the returned region information. -/
theorem generic_segment_ok {unknown : Bool} {ri : RegionInfo} {b : Bitmap}
    (ok : decodeGenericSegment L data unknown = .ok (ri,b)) :
    b.width = ri.width ∧ b.height = ri.height ∧ Fits L b ∧
      b.data.size = packed ri.width ri.height ∧ b.data.size ≤ maxPacked L := by
  rw [← meterGenericSegment_eq] at ok
  obtain ⟨w,h,f⟩ := (meterGenericSegment_bound L data unknown (Nat.le_refl _)).post ri b ok
  exact ⟨w,h,f,by rw [← w,← h]; exact b.size_eq,f.bytes⟩

end JBIG2.Resources
