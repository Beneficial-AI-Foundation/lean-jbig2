import JBIG2Spec.RoundTrip.Paint
import JBIG2Spec.Decode.Stored

/-!
# C12: page make-up for a single full-page region

Plan.md §§4–5, T.88 (08/2018) 7.4.8–10 and 8.2. Both page encoders use
one region. An unknown-height buffer starts empty and grows to the actual
height during placement. A striped page has one inclusive end row, even
when its height was known at the page information segment.
-/

namespace JBIG2.Encode.RoundTrip

/-- The initial checked buffer, with no rows for an unknown height. -/
def initialPage (L : Limits) (p : Page) : Spec.PageState :=
  { limits := L, info := p.info,
    bitmap := .new p.info.width (if p.info.height = unknownPageHeight then 0 else p.info.height)
      p.info.flags.defaultPixel }

/-- The page immediately after drawing the full-page region. -/
def paintedPage (L : Limits) (p : Page) : Spec.PageState :=
  { limits := L, info := p.info, bitmap := p.bitmap.toSpec }

/-- The page ready for emission, including the end row exactly when striped. -/
def finalPage (L : Limits) (p : Page) : Spec.PageState :=
  { paintedPage L p with
    endRow := if p.info.striped then some (p.bitmap.height - 1) else none }

/-- The per-segment work cap leaves the page allocation limits unchanged. -/
theorem pageFits_forSegment {L : Limits} {p : Page} (hp : pageFits L p = true) (len : Nat) :
    pageFits (L.forSegment len) p = true := hp

/-- The final packed page fits both budgets, including after growth from zero rows. -/
theorem pageFits_bytes {L : Limits} {p : Page} (hp : pageFits L p = true) :
    Control.packedBytes p.bitmap.width p.bitmap.height ≤ L.maxDecodedBytes ∧
    Control.packedBytes p.bitmap.width p.bitmap.height ≤ L.maxRetainedBytes := by
  simp only [pageFits, decide_eq_true_eq] at hp
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, bytes⟩ := hp
  exact bytes

/-- Both allocation cases pass the size check of the page information segment. -/
theorem initialPage_new {L : Limits} {p : Page} (hp : pageFits L p = true) (off : Nat) :
    Spec.PageState.new L p.info off = .ok (initialPage L p) := by
  simp only [pageFits, decide_eq_true_eq] at hp
  obtain ⟨_, _, _, hw, _, _, _, _, hh, _, _, _, _, _, _, w, h, area, _⟩ := hp
  have hc : checkBitmapSize L p.info.width
      (if p.info.height = unknownPageHeight then 0 else p.info.height) .page off = .ok () := by
    apply (checkBitmapSize_ok_iff ..).mpr
    rw [hw]
    split
    · simp [w]
    · rename_i hn
      rw [hh.resolve_right (fun he => hn he.1)]
      exact ⟨w, h, area⟩
  simp only [Spec.PageState.new, hc, bind, Except.bind]
  rfl

/-- Initial state at the effective limits of the page information segment. -/
theorem initialPage_new_forSegment {L : Limits} {p : Page} (hp : pageFits L p = true)
    (len off : Nat) :
    Spec.PageState.new (L.forSegment len) p.info off = .ok (initialPage (L.forSegment len) p) :=
  initialPage_new (pageFits_forSegment hp len) off

/-- The initial byte charge is the one used by the symbol-body guard. -/
theorem initialPage_bytes (L : Limits) {p : Page} {L₀ : Limits} (hp : pageFits L₀ p = true) :
    (initialPage L p).bitmap.bytes = if p.info.height = unknownPageHeight then 0
      else Control.packedBytes p.bitmap.width p.bitmap.height := by
  simp only [pageFits, decide_eq_true_eq] at hp
  obtain ⟨_, _, _, hw, _, _, _, _, hh, _⟩ := hp
  simp only [initialPage, Spec.Bitmap.bytes, Spec.Bitmap.new, hw]
  split
  · exact Nat.mul_zero _
  · rename_i hn
    rw [hh.resolve_right (fun he => hn he.1)]
    rfl

/-- Page information alone fits the retained budget, before any dictionary arrives. -/
theorem initialPage_retained (P : Limits) {L : Limits} {p : Page} (hp : pageFits L p = true) :
    (initialPage P p).bitmap.bytes ≤ L.maxRetainedBytes := by
  rw [initialPage_bytes P hp]
  split
  · exact Nat.zero_le _
  · exact (pageFits_bytes hp).2

private theorem grow_empty (w h : Nat) (fill : Bool) :
    (Spec.Bitmap.new w 0 fill).growTo h fill = Spec.Bitmap.new w h fill := by
  unfold Spec.Bitmap.growTo
  rw [ite_eq_left (show (Spec.Bitmap.new w 0 fill).height ≤ h from Nat.zero_le h)]
  apply Spec.Bitmap.ext (Spec.Bitmap.wf_ofFn ..) (Spec.Bitmap.wf_new ..) rfl rfl
  intro x y _ _
  rw [Spec.Bitmap.get_ofFn, Spec.Bitmap.get_new _ h fill]
  simp [Spec.Bitmap.new]

/-- Before drawing, the entire page is filled with its page default pixel.
A known-height buffer already has this size. -/
theorem initialPage_ensureRows {L : Limits} {p : Page} (hp : pageFits L p = true) (off : Nat) :
    (initialPage L p).ensureRows p.bitmap.height off = .ok
      { limits := L, info := p.info,
        bitmap := Spec.Bitmap.new p.bitmap.width p.bitmap.height p.defaultPixel } := by
  simp only [pageFits, decide_eq_true_eq] at hp
  obtain ⟨_, _, _, hw, _, _, hpos, _, hh, _, _, _, _, hf, _, w, h, area, _⟩ := hp
  have hc : checkBitmapSize L p.bitmap.width p.bitmap.height .page off = .ok () :=
    (checkBitmapSize_ok_iff ..).mpr ⟨w, h, area⟩
  simp only [Spec.PageState.ensureRows, initialPage, Spec.PageState.unknownHeight,
    Spec.PageState.defaultPixel, hw, hf, bind, Except.bind, pure, Except.pure]
  by_cases he : p.info.height = unknownPageHeight
  · simp only [he, ↓reduceIte, decide_true, Bool.not_true, Bool.false_or]
    have hn : ¬ p.bitmap.height ≤ (Spec.Bitmap.new p.bitmap.width 0
        p.info.flags.defaultPixel).height := Nat.not_le.mpr hpos
    simp only [hn, decide_false, Bool.false_eq_true, ↓reduceIte, grow_empty]
    rw [show (Spec.Bitmap.new p.bitmap.width 0 p.info.flags.defaultPixel).width =
      p.bitmap.width from rfl, hc]
  · have heq := hh.resolve_right (fun e => he e.1)
    simp only [he, ↓reduceIte, decide_false, Bool.not_false, Bool.true_or]
    rw [heq]

/-- The page-level operator is accepted in strict mode and with the lenient
operator option, whether the header allows an override or requires the default. -/
theorem initialPage_regionOp (L : Limits) (p : Page) (off : Nat) (lenient : Bool) :
    (initialPage L p).regionOp (pageRegion p).op off lenient = .ok (pageRegion p).op := by
  simp only [Spec.PageState.regionOp, initialPage, pageRegion]
  by_cases hop : p.info.flags.opOverride = true <;> simp [hop]

/-- Both encoded bodies paint the original raster at the origin. -/
theorem initialPage_placeRegion {L : Limits} {p : Page} (hp : pageFits L p = true)
    (hc : canPaint p = true) (off : Nat) (lenient : Bool) :
    (initialPage L p).placeRegion (pageRegion p) (sourceBitmap p) off lenient =
      .ok (paintedPage L p) := by
  simp only [Spec.PageState.placeRegion, initialPage_regionOp, height_sourceBitmap,
    show (pageRegion p).y = 0 from rfl, Nat.zero_add, bind, Except.bind, pure, Except.pure,
    initialPage_ensureRows hp, show (pageRegion p).x = 0 from rfl, Int.natCast_zero,
    combine_sourceBitmap hc]
  rfl

/-- The complete raster occupies exactly the bytes allowed by the encoder. -/
theorem paintedPage_bytes (L : Limits) (p : Page) :
    (paintedPage L p).bitmap.bytes = Control.packedBytes p.bitmap.width p.bitmap.height := rfl

/-- When no stripe marker is written the region already has the final state. -/
theorem paintedPage_unstriped (L : Limits) {p : Page} (hs : p.info.striped = false) :
    paintedPage L p = finalPage L p := by
  simp [finalPage, hs, paintedPage]

/-- The first and only stripe is within the maximum stripe bound. Its inclusive
end row is already in the painted buffer, so no further allocation occurs. -/
theorem paintedPage_endOfStripe {L : Limits} {p : Page} (hp : pageFits L p = true)
    (hs : p.info.striped = true) (off : Nat) :
    (paintedPage L p).endOfStripe (p.bitmap.height - 1) off = .ok (finalPage L p) := by
  simp only [pageFits, decide_eq_true_eq] at hp
  obtain ⟨_, _, _, _, _, _, hpos, hlt, hh, _, _, _, hm, _⟩ := hp
  have hb : ¬ p.info.height ≤ p.bitmap.height - 1 := by omega
  have hmax : ¬ p.info.maxStripe < p.bitmap.height - 1 := Nat.not_lt.mpr (hm hs)
  simp only [Spec.PageState.endOfStripe, paintedPage, finalPage, hs, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure, hb, decide_false,
    Bool.and_false, hmax, Spec.PageState.ensureRows, Bitmap.toSpec_height,
    Nat.sub_add_cancel hpos, Nat.le_refl, decide_true, Bool.or_true]

/-- Apply the optional stripe marker exactly as emitted by the encoder. -/
theorem paintedPage_complete {L : Limits} {p : Page} (hp : pageFits L p = true) (off : Nat) :
    (if p.info.striped then (paintedPage L p).endOfStripe (p.bitmap.height - 1) off
     else .ok (paintedPage L p)) = .ok (finalPage L p) := by
  split
  · exact paintedPage_endOfStripe hp ‹_› off
  · rename_i hs
    exact congrArg Except.ok (paintedPage_unstriped L (Bool.eq_false_iff.mpr hs))

/-- Page information gives the raster height directly, or the sole stripe
marker supplies the final height of an initially empty buffer. -/
theorem finalPage_height {L : Limits} {p : Page} (hp : pageFits L p = true) :
    (finalPage L p).finalHeight = some p.bitmap.height := by
  simp only [pageFits, decide_eq_true_eq] at hp
  obtain ⟨_, _, _, _, _, _, hpos, hlt, hh, _⟩ := hp
  change (if decide (p.info.height = unknownPageHeight) then
    (if p.info.striped then some (p.bitmap.height - 1) else none).map (· + 1)
    else some p.info.height) = some p.bitmap.height
  simp only [decide_eq_true_eq]
  rcases hh with he | ⟨he, hs⟩
  · rw [he, ite_eq_right (Nat.ne_of_lt hlt)]
  · simp [he, hs, Nat.sub_add_cancel hpos]

/-- Emission returns the original visible bitmap for either page-height form. -/
theorem finalPage_finish {L : Limits} {p : Page} (hp : pageFits L p = true) (off : Nat) :
    (finalPage L p).finish off = .ok p.bitmap.toSpec := by
  rw [Spec.PageState.finish, finalPage_height hp]
  simp [finalPage, paintedPage, Spec.Bitmap.cropTo]

/-- The final page's fill colour agrees with the input page's default pixel. -/
theorem finalPage_defaultPixel {L : Limits} {p : Page} (hp : pageFits L p = true) :
    (finalPage L p).defaultPixel = p.defaultPixel := by
  simp only [pageFits, decide_eq_true_eq] at hp
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hf, _⟩ := hp
  exact hf.symm

end JBIG2.Encode.RoundTrip
