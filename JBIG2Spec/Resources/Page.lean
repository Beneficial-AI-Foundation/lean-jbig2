import JBIG2Spec.Resources.Bitmap

/-!
# Page make-up resources (T.88 7.4.8, 7.4.10, 8.2)

Count fixed-size checks by dispatch, bytes initialized, pushed or extracted,
and the clipped row and byte loops of combination. Bytes are logical packed
requests. An in-place combination needs no additional rows. Returning the
uncropped buffer at finish needs no extraction. A guard rejection happens
before any allocation in that operation.
-/

namespace JBIG2.Resources

/-- Only the two bitmap limits are retained here. A page created under one
segment's work budget can be used by a later segment. -/
structure PageInv (L : Limits) (st : PageState) : Prop where
  side : st.limits.maxPageSide = L.maxPageSide
  area : st.limits.maxPageArea = L.maxPageArea
  fits : Fits L st.bitmap
  width : st.bitmap.width = st.info.width
  known : st.unknownHeight = false → st.bitmap.height = st.info.height
  stripe : ∀ row, st.endRow = some row → st.info.striped = true ∧ row < st.bitmap.height

variable {L : Limits} {st t : PageState} {h o : Nat}

theorem PageInv.localFits (p : PageInv L st) : Fits st.limits st.bitmap := by
  unfold Fits Dims
  rw [p.side,p.area]
  exact p.fits

theorem PageInv.final (p : PageInv L st) (ok : st.finalHeight = some h) :
    h ≤ st.bitmap.height := by
  unfold PageState.finalHeight at ok
  cases hu : st.unknownHeight with
  | false =>
    simp [hu] at ok
    rw [p.known hu, ok]
    exact Nat.le_refl _
  | true =>
    cases he : st.endRow with
    | none => simp [hu,he] at ok
    | some row =>
      simp [hu,he] at ok
      rw [← ok]
      exact (p.stripe row he).2

/-- Packed bytes newly requested by an operation, including a cropped copy. -/
structure PageMeter (α : Type) where
  out : Except Error α
  work : Nat
  bytes : Nat

/-- Cumulative packed growth is the sum of successful increments. -/
structure PageUpdate (L : Limits) (st t : PageState) (bytes : Nat) : Prop where
  valid : PageInv L t
  limits : t.limits = st.limits
  info : t.info = st.info
  height : st.bitmap.height ≤ t.bitmap.height
  size : t.bitmap.data.size = st.bitmap.data.size + bytes
  pushed : bytes = packed st.bitmap.width (t.bitmap.height - st.bitmap.height)

/-- Creation and growth count the initial fill or the number of new
bytes in `Bitmap.growTo`, with one dispatch even on rejection. -/
def meterPageBuffer (initial : Nat) (out : Except Error PageState) : PageMeter PageState :=
  let bytes := match out with
    | .error _ => 0
    | .ok t => t.bitmap.data.size - initial
  ⟨out,1 + bytes,bytes⟩

def meterPageNew (L : Limits) (pi : PageInfo) (o : Nat) : PageMeter PageState :=
  meterPageBuffer 0 (PageState.new L pi o)

def meterPageRows (st : PageState) (h o : Nat) : PageMeter PageState :=
  meterPageBuffer st.bitmap.data.size (st.ensureRows h o)

theorem pageNew_bound (L : Limits) (pi : PageInfo) (o : Nat) :
    let h := if pi.height = unknownPageHeight then 0 else pi.height
    let m := meterPageNew L pi o
    m.out = PageState.new L pi o ∧ m.work ≤ 1 + maxPacked L ∧ m.bytes ≤ maxPacked L ∧
    match m.out with
    | .error e => m.bytes = 0 ∧ SizeFailure L pi.width h .page o e
    | .ok t => PageInv L t ∧ t.info = pi ∧ t.endRow = none ∧ t.bitmap.height = h ∧
        m.bytes = packed pi.width h := by
  have result := page_new L pi o
  dsimp only
  refine ⟨rfl, ?_⟩
  unfold meterPageNew meterPageBuffer
  cases hn : PageState.new L pi o with
  | error e =>
    rw [hn] at result
    exact ⟨Nat.le_add_right .., Nat.zero_le _, rfl, result⟩
  | ok t =>
    rw [hn] at result
    obtain ⟨limits,w,height,fit,size,le⟩ := result
    have fields : t.info = pi ∧ t.endRow = none := by
      simp only [PageState.new, bind, Except.bind, pure, Except.pure] at hn
      split at hn <;> cases hn
      exact ⟨rfl,rfl⟩
    refine ⟨Nat.add_le_add_left le _, le, ?_, fields.1, fields.2, height, size⟩
    refine ⟨by rw [limits], by rw [limits], fit, w.trans (congrArg PageInfo.width fields.1.symm),
      ?_, ?_⟩
    · simp only [PageState.unknownHeight, fields.1, decide_eq_false_iff_not]
      intro known
      rw [height, ite_eq_right known]
    · simp [fields.2]

theorem PageInv.rows (p : PageInv L st) (ok : st.ensureRows h o = .ok t) :
    PageUpdate L st t (t.bitmap.data.size - st.bitmap.data.size) ∧
    t.endRow = st.endRow ∧
    t.bitmap.height = (if st.unknownHeight then max st.bitmap.height h else st.bitmap.height) := by
  obtain ⟨limits,w,height,fit,size,_⟩ := ensure_ok p.localFits ok
  have fields : t.info = st.info ∧ t.endRow = st.endRow := by
    simp only [PageState.ensureRows, bind, Except.bind, pure, Except.pure] at ok
    split at ok
    · cases ok; exact ⟨rfl,rfl⟩
    · split at ok <;> cases ok
      exact ⟨rfl,rfl⟩
  have le : st.bitmap.height ≤ t.bitmap.height := by
    rw [height]; split <;> omega
  have valid : PageInv L t := by
    unfold Fits Dims at fit
    rw [p.side,p.area] at fit
    refine ⟨by rw [limits,p.side], by rw [limits,p.area], fit, by rw [w,fields.1,p.width],
      ?_, ?_⟩
    · intro known
      have k : st.unknownHeight = false := by
        simpa only [PageState.unknownHeight, fields.1] using known
      simp [height,k,fields.1,p.known k]
    · intro row eq
      rw [fields.2] at eq
      obtain ⟨striped,lt⟩ := p.stripe row eq
      exact ⟨by rw [fields.1,striped],Nat.lt_of_lt_of_le lt le⟩
  exact ⟨⟨valid,limits,fields.1,le,by omega,by omega⟩,fields.2,height⟩

theorem pageRows_bound (p : PageInv L st) (h o : Nat) :
    let m := meterPageRows st h o
    m.out = st.ensureRows h o ∧ m.work ≤ 1 + maxPacked L ∧ m.bytes ≤ maxPacked L ∧
    match m.out with
    | .error e => m.bytes = 0 ∧ st.unknownHeight = true ∧ st.bitmap.height < h ∧
        SizeFailure st.limits st.bitmap.width h .page o e
    | .ok t => PageUpdate L st t m.bytes ∧ t.endRow = st.endRow := by
  refine ⟨rfl, ?_⟩
  unfold meterPageRows meterPageBuffer
  cases he : st.ensureRows h o with
  | error => exact ⟨Nat.le_add_right ..,Nat.zero_le _,rfl,(ensure_error_iff ..).mp he⟩
  | ok t =>
    obtain ⟨u,eq,_⟩ := p.rows he
    have le := Nat.le_trans (Nat.sub_le t.bitmap.data.size st.bitmap.data.size) u.valid.fits.bytes
    exact ⟨Nat.add_le_add_left le _,le,u,eq⟩

/-- Guard dispatch and growth before combining. Charge a dispatch and
either the row-tail writes for a reused source or both loop lengths
from `combine_eq_loop`. -/
def meterPagePlace (st : PageState) (ri : RegionInfo) (b : Bitmap) (o : Nat)
    (lenient : Bool) : PageMeter PageState :=
  match st.regionOp ri.op o lenient with
  | .error e => ⟨.error e,1,0⟩
  | .ok op =>
    let m := meterPageRows st (ri.y + b.height) o
    match m.out with
    | .error e => ⟨.error e,1+m.work,m.bytes⟩
    | .ok t =>
      let n := combineCounts t.bitmap b ri.x ri.y
      let cost := if t.canReuse b ri.x ri.y op then
          if b.width % 8 = 0 then 0 else b.height
        else n.2 + n.1*n.2
      let dst := t.compose b ri.x ri.y op
      ⟨.ok {t with bitmap := dst, white := none},1+m.work+1+cost,m.bytes⟩

theorem meterPagePlace_eq (st : PageState) (ri : RegionInfo) (b : Bitmap) (o : Nat)
    (lenient : Bool) :
    (meterPagePlace st ri b o lenient).out = st.placeRegion ri b o lenient := by
  simp only [meterPagePlace, meterPageRows, meterPageBuffer, PageState.placeRegion,
    bind, Except.bind, pure, Except.pure]
  cases st.regionOp ri.op o lenient <;> cases st.ensureRows (ri.y + b.height) o <;> rfl

/-- Worst case across creation, growth, stripe, placement and finish. -/
def pageWork (L : Limits) : Nat := 3 + maxPacked L + L.maxPageSide + maxPacked L

/-- A successful operation preserves the page and accounts for the new
buffer exactly. A rejected operation adds no bytes. -/
structure PageBound (L : Limits) (st : PageState) (m : PageMeter PageState) : Prop where
  work : m.work ≤ pageWork L
  bytes : m.bytes ≤ maxPacked L
  error : ∀ e, m.out = .error e → m.bytes = 0
  post : ∀ t, m.out = .ok t → PageUpdate L st t m.bytes

private theorem PageUpdate.sameShape {n : Nat} (u : PageUpdate L st t n)
    (b : Bitmap) (w : b.width = t.bitmap.width) (h : b.height = t.bitmap.height) :
    PageUpdate L st {t with bitmap := b, white := none} n := by
  have p := u.valid
  refine ⟨?_,u.limits,u.info,?_,?_,?_⟩
  · refine ⟨p.side,p.area,?_,w.trans p.width,fun k => h.trans (p.known k),?_⟩
    · dsimp only [Fits]
      rw [w,h]
      exact p.fits
    · intro row eq
      obtain ⟨stripe,lt⟩ := p.stripe row eq
      exact ⟨stripe,by dsimp only; rw [h]; exact lt⟩
  · dsimp only
    rw [h]
    exact u.height
  · dsimp only
    rw [b.size_eq, w, h, ← t.bitmap.size_eq]
    exact u.size
  · dsimp only
    rw [h]
    exact u.pushed

theorem PageUpdate.combine {n : Nat} (u : PageUpdate L st t n)
    (b : Bitmap) (x y : Int) (op : CombOp) :
    PageUpdate L st {t with bitmap := t.bitmap.combine b x y op, white := none} n :=
  u.sameShape _ (Bitmap.width_combine ..) (Bitmap.height_combine ..)

theorem pagePlace_bound (p : PageInv L st) (ri : RegionInfo) (b : Bitmap) (o : Nat)
    (lenient : Bool) :
    PageBound L st (meterPagePlace st ri b o lenient) := by
  unfold meterPagePlace
  split
  · exact ⟨by dsimp only; unfold pageWork; omega, Nat.zero_le _, (fun _ _ => rfl),
      fun _ ok => by cases ok⟩
  obtain ⟨_,work,bytes,post⟩ := pageRows_bound p (ri.y + b.height) o
  dsimp only
  split
  · rename_i e eq
    rw [eq] at post
    exact ⟨by dsimp only; unfold pageWork; omega, bytes, (fun _ _ => post.1),
      fun _ ok => by cases ok⟩
  · rename_i t eq
    rw [eq] at post
    obtain ⟨u,_⟩ := post
    obtain ⟨_,rows,cells⟩ := u.valid.fits.combine_work b ri.x ri.y ri.op
    refine ⟨?_,bytes,(fun _ ok => by cases ok),?_⟩
    · dsimp only
      unfold pageWork
      split
      · rename_i hg
        obtain ⟨_,_,_,_,_,hh⟩ := of_decide_eq_true hg
        have le := u.valid.fits.2.1
        split <;> omega
      · omega
    · intro dest ok
      cases ok
      dsimp only
      apply u.sameShape <;> unfold PageState.compose <;> split
      · rename_i hg
        exact b.clearPadding_shape.1.trans (of_decide_eq_true hg).2.2.2.2.1
      · exact Bitmap.width_combine ..
      · rename_i hg
        exact b.clearPadding_shape.2.trans (of_decide_eq_true hg).2.2.2.2.2
      · exact Bitmap.height_combine ..

/-- Validate stripe metadata in decoder order. Each of the four malformed
cases precludes the row check and any growth. -/
def pageStripeCheck (st : PageState) (row o : Nat) : Except Error Unit :=
  if !st.info.striped then .error (.malformed .page o row 2) else
  let delta := match st.endRow with
    | none => some row
    | some prev => if row ≤ prev then none else some (row - prev)
  match delta with
  | none => .error (.malformed .page o row 3)
  | some stripe =>
    if !st.unknownHeight && st.info.height ≤ row then .error (.malformed .page o row 4)
    else if st.info.maxStripe < stripe then .error (.malformed .page o row 5)
    else .ok ()

def meterPageStripe (st : PageState) (row o : Nat) : PageMeter PageState :=
  match pageStripeCheck st row o with
  | .error e => ⟨.error e,1,0⟩
  | .ok () =>
    let m := meterPageRows st (row+1) o
    ⟨m.out.map (fun t => {t with endRow := some row}),1+m.work,m.bytes⟩

theorem meterPageStripe_eq (st : PageState) (row o : Nat) :
    (meterPageStripe st row o).out = st.endOfStripe row o := by
  cases stp : st.info.striped <;> cases ending : st.endRow <;>
    simp only [meterPageStripe, pageStripeCheck, PageState.endOfStripe, meterPageRows,
      meterPageBuffer, bind, Except.bind, pure, Except.pure, stp, ending,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  · rfl
  · rfl
  · by_cases h : (!st.unknownHeight && decide (st.info.height ≤ row)) = true
    · simp only [h, ↓reduceIte]; rfl
    simp only [h]
    by_cases m : st.info.maxStripe < row
    · simp only [m, ↓reduceIte]; rfl
    simp only [m, ↓reduceIte]
    cases st.ensureRows (row+1) o <;> rfl
  · rename_i prev
    by_cases e : row ≤ prev
    · simp only [e, ↓reduceIte]; rfl
    simp only [e, ↓reduceIte]
    by_cases h : (!st.unknownHeight && decide (st.info.height ≤ row)) = true
    · simp only [h, ↓reduceIte]; rfl
    simp only [h]
    by_cases m : st.info.maxStripe < row - prev
    · simp only [m, ↓reduceIte]; rfl
    simp only [m, ↓reduceIte]
    cases st.ensureRows (row+1) o <;> rfl

theorem PageInv.stripeUpdate (p : PageInv L st) {row : Nat}
    (check : pageStripeCheck st row o = .ok ()) (ok : st.ensureRows (row+1) o = .ok t) :
    PageUpdate L st {t with endRow := some row} (t.bitmap.data.size - st.bitmap.data.size) := by
  obtain ⟨u,_,height⟩ := p.rows ok
  have allowed : st.info.striped = true ∧ (st.unknownHeight = false → row < st.info.height) := by
    unfold pageStripeCheck at check
    split at check
    · cases check
    rename_i striped
    simp at striped
    refine ⟨striped,?_⟩
    intro known
    by_cases bad : st.info.height ≤ row
    · simp [known,bad] at check
      split at check <;> cases check
    · omega
  refine ⟨⟨u.valid.side,u.valid.area,u.valid.fits,u.valid.width,u.valid.known,?_⟩,
    u.limits,u.info,u.height,u.size,u.pushed⟩
  intro last eq
  dsimp only at eq
  cases eq
  refine ⟨u.info.symm ▸ allowed.1, ?_⟩
  dsimp only
  rw [height]
  cases hu : st.unknownHeight with
  | true => simp only [↓reduceIte]; omega
  | false => simpa [p.known hu] using allowed.2 hu

theorem pageStripe_bound (p : PageInv L st) (row o : Nat) :
    PageBound L st (meterPageStripe st row o) := by
  unfold meterPageStripe
  split
  · exact ⟨by dsimp only; unfold pageWork; omega, Nat.zero_le _, (fun _ _ => rfl),
      fun _ ok => by cases ok⟩
  rename_i check
  obtain ⟨eq, work, bytes, post⟩ := pageRows_bound p (row+1) o
  refine ⟨by dsimp only; unfold pageWork; omega, bytes, ?_, ?_⟩
  · dsimp only
    cases h : (meterPageRows st (row+1) o).out with
    | error => rw [h] at post; exact fun _ _ => post.1
    | ok => exact fun _ e => by cases e
  · simp only [meterPageRows, meterPageBuffer]
    cases h : st.ensureRows (row+1) o with
    | error => exact fun _ e => by cases e
    | ok t =>
      intro dest e
      cases e
      exact p.stripeUpdate check h

/-- A strict crop copies exactly the resulting packed prefix. -/
def meterPageFinish (st : PageState) (o : Nat) : PageMeter Bitmap :=
  match st.finalHeight with
  | none => ⟨.error (.malformed .page o 0 6),1,0⟩
  | some h =>
    let n := if h < st.bitmap.height then packed st.bitmap.width h else 0
    ⟨.ok (st.bitmap.cropTo h),1+n,n⟩

theorem meterPageFinish_eq (st : PageState) (o : Nat) :
    (meterPageFinish st o).out = st.finish o := by
  unfold meterPageFinish PageState.finish
  cases st.finalHeight <;> rfl

theorem pageFinish_bound (p : PageInv L st) (o : Nat) :
    let m := meterPageFinish st o
    m.work ≤ 1 + maxPacked L ∧ m.bytes ≤ maxPacked L ∧
    match m.out with
    | .error e => m.bytes = 0 ∧ st.finalHeight = none ∧ e = .malformed .page o 0 6
    | .ok a => st.finalHeight = some a.height ∧ a.width = st.info.width ∧
        Fits L a ∧ a.data.size = packed st.info.width a.height ∧
        a.data.size ≤ st.bitmap.data.size ∧
        m.bytes = (if a.height < st.bitmap.height then a.data.size else 0) := by
  unfold meterPageFinish
  cases he : st.finalHeight with
  | none => exact ⟨Nat.le_add_right .., Nat.zero_le _, rfl, rfl, rfl⟩
  | some h =>
    have le := p.final he
    obtain ⟨width,height,size,small⟩ := crop_size st.bitmap h
    rw [Nat.min_eq_left le] at height size
    have fits := p.fits.crop h
    have cost : (if h < st.bitmap.height then packed st.bitmap.width h else 0) ≤ maxPacked L := by
      split
      · rw [← size]; exact fits.bytes
      · exact Nat.zero_le _
    exact ⟨Nat.add_le_add_left cost _, cost, congrArg some height.symm, width.trans p.width,
      fits, by rw [height,← p.width,size], small, by dsimp only; rw [height,size]⟩

end JBIG2.Resources
