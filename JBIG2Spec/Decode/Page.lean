import JBIG2.Page
import JBIG2Spec.CombineEquiv

/-!
# Page make-up over pixels (Plan.md §§4 C11, 5.1, 7, T.88 7.4.8–10 and clause 8)

A page with unknown height starts empty. It grows when a region or stripe needs
more rows and ends at the last declared end row. The operator and stripe checks
follow the reading documented in `JBIG2/Page.lean`. Each simulation maps only
the successful result, so the equalities include every error field and offset.
-/

namespace JBIG2

/-- Extend a bitmap to at least `h` rows, filling every new pixel. -/
def Spec.Bitmap.growTo (b : Spec.Bitmap) (h : Nat) (fill : Bool) : Spec.Bitmap :=
  if b.height ≤ h then
    .ofFn b.width h fun x y => if y < b.height then b.get x y else fill
  else b

/-- Keep at most the first `h` rows. -/
def Spec.Bitmap.cropTo (b : Spec.Bitmap) (h : Nat) : Spec.Bitmap :=
  if h < b.height then .ofFn b.width h b.get else b

namespace Bitmap

/-- Appending packed bytes preserves every old pixel and fills the added rows. -/
theorem toSpec_growTo (b : Bitmap) (h : Nat) (fill : Bool) :
    (b.growTo h fill).toSpec = b.toSpec.growTo h fill := by
  unfold growTo Spec.Bitmap.growTo
  rw [toSpec_height]
  split
  · refine Spec.Bitmap.ext (toSpec_wf _) (Spec.Bitmap.wf_ofFn ..) rfl rfl ?_
    intro x y hx hy
    change x < b.width at hx
    change y < h at hy
    rw [toSpec_get, Spec.Bitmap.get_ofFn, decide_eq_true ⟨hx, hy⟩, Bool.true_and,
        toSpec_get]
    simp only [get, stride, hx, hy, true_and, ↓reduceDIte, getElem_pushN]
    by_cases old : y < b.height
    · have idx : y * strideOf b.width + x / 8 < b.data.size := by
        rw [b.size_eq]
        exact index_lt old (div8_lt_strideOf hx)
      simp [idx, old]
    · have idx : ¬ y * strideOf b.width + x / 8 < b.data.size := by
        rw [b.size_eq, Nat.mul_comm _ b.height]
        have := Nat.mul_le_mul_right (strideOf b.width) (Nat.le_of_not_lt old)
        omega
      simp only [old, idx, ↓reduceDIte, ↓reduceIte]
      cases fill
      · exact bitAt_zero _
      · exact bitAt_ff (Nat.mod_lt _ (by decide))
  · rfl

/-- Extracting whole rows keeps exactly their visible pixels. -/
theorem toSpec_cropTo (b : Bitmap) (h : Nat) :
    (b.cropTo h).toSpec = b.toSpec.cropTo h := by
  unfold cropTo Spec.Bitmap.cropTo
  rw [toSpec_height]
  split
  · rename_i lt
    refine Spec.Bitmap.ext (toSpec_wf _) (Spec.Bitmap.wf_ofFn ..) rfl rfl ?_
    intro x y hx hy
    change x < b.width at hx
    change y < h at hy
    rw [toSpec_get, Spec.Bitmap.get_ofFn, decide_eq_true ⟨hx, hy⟩, Bool.true_and,
        toSpec_get]
    simp [get, stride, hx, hy, Nat.lt_trans hy lt, ByteArray.getElem_extract]
  · rfl

end Bitmap

/-- State of one page with a pixel-list buffer and the last declared end row. -/
structure Spec.PageState where
  /-- Limits for initial allocation and any growth. -/
  limits : Limits
  /-- Original page information, even when the height was unknown. -/
  info : PageInfo
  /-- The visible raster so far. -/
  bitmap : Spec.Bitmap
  /-- Last end-of-stripe row, if present. -/
  endRow : Option Nat := none

namespace Spec.PageState

/-- The unknown-height sentinel of 7.4.8.2. -/
def unknownHeight (st : PageState) : Bool := st.info.height = unknownPageHeight

/-- Fill value from the page flags. -/
def defaultPixel (st : PageState) : Bool := st.info.flags.defaultPixel

/-- Initialise the checked page buffer (8.2 steps 1–3). -/
def new (L : Limits) (pi : PageInfo) (offset : Nat := 0) : Except Error PageState := do
  let h := if pi.height = unknownPageHeight then 0 else pi.height
  checkBitmapSize L pi.width h .page offset
  return { limits := L, info := pi, bitmap := .new pi.width h pi.flags.defaultPixel }

/-- Only unknown-height pages can gain rows. Check limits before growth. -/
def ensureRows (st : PageState) (h offset : Nat) : Except Error PageState := do
  if !st.unknownHeight || h ≤ st.bitmap.height then return st
  checkBitmapSize st.limits st.bitmap.width h .page offset
  return { st with bitmap := st.bitmap.growTo h st.defaultPixel }

/-- Check the region operator against the page flags (7.4.8.5). -/
def regionOp (st : PageState) (op : CombOp) (offset : Nat) (lenientOp : Bool := false) :
    Except Error CombOp :=
  if st.info.flags.opOverride || lenientOp || op == st.info.flags.defaultOp then .ok op
  else .error (Error.malformed .page offset op.toNat 1)

/-- Place an immediate region by clipped pixel-wise composition (8.2 step 5a). -/
def placeRegion (st : PageState) (ri : RegionInfo) (b : Bitmap) (offset : Nat := 0)
    (lenientOp : Bool := false) : Except Error PageState := do
  let op ← st.regionOp ri.op offset lenientOp
  let st ← st.ensureRows (ri.y + b.height) offset
  return { st with bitmap := st.bitmap.combine b ri.x ri.y op }

/-- Check striping, order, page bounds and stripe size before extending the page
through the inclusive last row (7.4.10). -/
def endOfStripe (st : PageState) (row : Nat) (offset : Nat := 0) : Except Error PageState := do
  if !st.info.striped then throw (Error.malformed .page offset row 2)
  let stripe ← match st.endRow with
    | some p =>
      if row ≤ p then throw (Error.malformed .page offset row 3)
      pure (row - p)
    | none => pure row
  if !st.unknownHeight && st.info.height ≤ row then
    throw (Error.malformed .page offset row 4)
  if st.info.maxStripe < stripe then throw (Error.malformed .page offset row 5)
  let st ← st.ensureRows (row + 1) offset
  return { st with endRow := some row }

/-- The declared height, or the row count from the last stripe. -/
def finalHeight (st : PageState) : Option Nat :=
  if st.unknownHeight then st.endRow.map (· + 1) else some st.info.height

/-- Finish the page, requiring an end row for an unknown height (8.2). -/
def finish (st : PageState) (offset : Nat := 0) : Except Error Bitmap :=
  match st.finalHeight with
  | some h => .ok (st.bitmap.cropTo h)
  | none => .error (Error.malformed .page offset 0 6)

end Spec.PageState

namespace PageState

/-- Abstract the packed buffer without changing any page metadata. -/
def toSpec (st : PageState) : Spec.PageState :=
  ⟨st.limits, st.info, st.bitmap.toSpec, st.endRow⟩

/-- Page creation agrees on both the checked size and the default fill. -/
theorem toSpec_new (L : Limits) (pi : PageInfo) (off : Nat) :
    Except.map toSpec (new L pi off) = Spec.PageState.new L pi off := by
  unfold new Spec.PageState.new
  dsimp only
  cases checkBitmapSize L pi.width (if pi.height = unknownPageHeight then 0 else pi.height)
      .page off with
  | error => rfl
  | ok => simp [bind, Except.bind, pure, Except.pure, Except.map, toSpec, Bitmap.toSpec_alloc]

/-- Growing the page agrees, including the limits error at the caller's offset. -/
theorem toSpec_ensureRows (st : PageState) (h off : Nat) :
    Except.map toSpec (st.ensureRows h off) = st.toSpec.ensureRows h off := by
  unfold ensureRows Spec.PageState.ensureRows
  rw [show st.toSpec.unknownHeight = st.unknownHeight from rfl,
      show st.toSpec.bitmap.height = st.bitmap.height from rfl,
      show st.toSpec.bitmap.width = st.bitmap.width from rfl,
      show st.toSpec.limits = st.limits from rfl]
  split
  · rfl
  · cases checkBitmapSize st.limits st.bitmap.width h .page off with
    | error => rfl
    | ok =>
      simp [bind, Except.bind, pure, Except.pure, Except.map, toSpec, Bitmap.toSpec_growTo,
        defaultPixel, Spec.PageState.defaultPixel]

private theorem get_clearTails (b : Bitmap) (c n i j : Nat) :
    (b.clearTails c n).get i j = b.get i j := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [Bitmap.clearTails, ih, Bitmap.get_setByte]
    split
    · rename_i h
      rw [Bitmap.bitAt_byteAt _ _ _ (Nat.mod_lt _ (by decide)),
        show 8 * c + i % 8 = i by omega, h.1]
    · rfl

private theorem toSpec_compose (st : PageState) (b : Bitmap) (x y : Nat) (op : CombOp) :
    (st.compose b x y op).toSpec = (st.bitmap.combine b x y op).toSpec := by
  unfold compose
  split
  · rename_i h
    obtain ⟨hw,rfl,rfl,rfl,w,h⟩ := of_decide_eq_true h
    obtain ⟨white,_⟩ := Option.isSome_iff_exists.mp hw
    obtain ⟨cw,ch⟩ := b.clearPadding_shape
    apply Spec.Bitmap.ext (Bitmap.toSpec_wf _) (Bitmap.toSpec_wf _)
      (by simp only [Bitmap.toSpec_width, Bitmap.width_combine, cw, w])
      (by simp only [Bitmap.toSpec_height, Bitmap.height_combine, ch, h])
    intro i j hi hj
    simp only [Bitmap.toSpec_width, Bitmap.toSpec_height, cw, ch] at hi hj
    have zero : st.bitmap.get i j = false := by rw [white.down]; simp [Bitmap.get_alloc]
    rw [Bitmap.toSpec_get, Bitmap.toSpec_get, Bitmap.get_combine, ite_eq_left (by omega), zero]
    unfold Bitmap.clearPadding
    split <;> simp [get_clearTails, CombOp.apply]
  · rfl

/-- Placement agrees for arbitrary coordinates and both operator policies.
C5 applies after successful operator and growth checks. -/
theorem toSpec_placeRegion (st : PageState) (ri : RegionInfo) (b : Bitmap)
    (off : Nat) (lenient : Bool) :
    Except.map toSpec (st.placeRegion ri b off lenient) =
      st.toSpec.placeRegion ri b.toSpec off lenient := by
  unfold placeRegion Spec.PageState.placeRegion
  rw [show st.toSpec.regionOp ri.op off lenient = st.regionOp ri.op off lenient from rfl,
      Bitmap.toSpec_height, ← toSpec_ensureRows]
  cases st.regionOp ri.op off lenient with
  | error => rfl
  | ok op =>
    cases st.ensureRows (ri.y + b.height) off with
    | error => rfl
    | ok =>
      simp [bind, Except.bind, pure, Except.pure, Except.map, toSpec, toSpec_compose, Bitmap.c5_combine]

/-- All four stripe checks, checked growth and end-row updates agree. -/
theorem toSpec_endOfStripe (st : PageState) (row off : Nat) :
    Except.map toSpec (st.endOfStripe row off) = st.toSpec.endOfStripe row off := by
  unfold endOfStripe Spec.PageState.endOfStripe
  simp only [show st.toSpec.info = st.info from rfl, show st.toSpec.endRow = st.endRow from rfl,
    show st.toSpec.unknownHeight = st.unknownHeight from rfl, ← toSpec_ensureRows]
  split
  · rfl
  · cases st.endRow <;> simp only [bind, Except.bind, pure, Except.pure]
    all_goals cases st.ensureRows (row + 1) off <;> repeat first | rfl | split

/-- The final crop and the missing-end-row error both agree. -/
theorem toSpec_finish (st : PageState) (off : Nat) :
    Except.map Bitmap.toSpec (st.finish off) = st.toSpec.finish off := by
  unfold finish Spec.PageState.finish
  rw [show st.toSpec.finalHeight = st.finalHeight from rfl]
  cases st.finalHeight <;> simp [Except.map, toSpec, Bitmap.toSpec_cropTo]

end PageState

end JBIG2
