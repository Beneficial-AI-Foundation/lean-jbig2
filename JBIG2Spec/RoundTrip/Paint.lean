import JBIG2Encode.Encode
import JBIG2Spec.CombineEquiv

/-!
# Full-page painting for both reference encoders (Plan §§4 C12, 5.3, T.88 7.4.8.5 and 8.2)

The region encoder inverts the external combination operator at the page's default
pixel. When both source colours give the same output, `canPaint` verifies that every
visible pixel has that colour. Row padding plays no role in `Bitmap.toSpec`.
-/

namespace JBIG2.Encode.RoundTrip

/-- The source has one complete row of pixels for each page row. -/
theorem sourceBitmap_wf (p : Page) : (sourceBitmap p).WF :=
  Spec.Bitmap.wf_ofFn ..

/-- The region source has the page raster width. -/
@[simp] theorem width_sourceBitmap (p : Page) :
    (sourceBitmap p).width = p.bitmap.width := rfl

/-- The region source has the actual raster height, including for striped pages. -/
@[simp] theorem height_sourceBitmap (p : Page) :
    (sourceBitmap p).height = p.bitmap.height := rfl

/-- The selected source pixel at any visible coordinate. -/
theorem get_sourceBitmap (p : Page) {x y : Nat} (hx : x < p.bitmap.width)
    (hy : y < p.bitmap.height) :
    (sourceBitmap p).get x y =
      sourcePixel (pageRegion p).op p.defaultPixel (p.bitmap.get x y) := by
  rw [sourceBitmap, Spec.Bitmap.get_ofFn, decide_eq_true ⟨hx, hy⟩, Bool.true_and]

/-- A source pixel obtains any target when the two outputs differ, and the
common output otherwise. This includes all five external operators. -/
theorem apply_sourcePixel (op : CombOp) (fill target : Bool)
    (h : op.apply fill false ≠ op.apply fill true ∨ target = op.apply fill false) :
    op.apply fill (sourcePixel op fill target) = target := by
  revert h
  cases op <;> cases fill <;> cases target <;> decide

/-- The encoder's page-wide test guarantees a correct choice at each pixel. -/
theorem apply_sourceBitmap {p : Page} (hp : canPaint p = true) {x y : Nat}
    (hx : x < p.bitmap.width) (hy : y < p.bitmap.height) :
    (pageRegion p).op.apply p.defaultPixel ((sourceBitmap p).get x y) = p.bitmap.get x y := by
  rw [get_sourceBitmap p hx hy]
  apply apply_sourcePixel
  simp [canPaint, Bitmap.toSpec, Spec.Bitmap.ofFn] at hp
  exact hp.imp_right fun hall => hall y hy x hx

/-- T.88 8.2 at a covered page coordinate. The region starts at the origin,
so the source and destination pixel indices agree. -/
theorem get_combine_sourceBitmap {p : Page} (hp : canPaint p = true) {x y : Nat}
    (hx : x < p.bitmap.width) (hy : y < p.bitmap.height) :
    ((Spec.Bitmap.new p.bitmap.width p.bitmap.height p.defaultPixel).combine
      (sourceBitmap p) 0 0 (pageRegion p).op).get x y = p.bitmap.get x y := by
  have hc : Spec.Bitmap.Covers (sourceBitmap p).width (sourceBitmap p).height 0 0 x y := by
    simp [Spec.Bitmap.Covers, hx, hy]
  rw [Spec.Bitmap.combine, Spec.Bitmap.get_ofFn, decide_eq_true ⟨hx, hy⟩, Bool.true_and,
      ite_eq_left hc, Spec.Bitmap.get_new, decide_eq_true ⟨hx, hy⟩, Bool.true_and,
      Int.sub_zero, Int.sub_zero]
  exact apply_sourceBitmap hp hx hy

/-- A single full-page region reconstructs the page bitmap in the pixel spec.
This equality needs no assumptions about packed row padding. -/
theorem combine_sourceBitmap {p : Page} (hp : canPaint p = true) :
    (Spec.Bitmap.new p.bitmap.width p.bitmap.height p.defaultPixel).combine
      (sourceBitmap p) 0 0 (pageRegion p).op = p.bitmap.toSpec := by
  refine Spec.Bitmap.ext (Spec.Bitmap.wf_ofFn ..) (Bitmap.toSpec_wf _) rfl rfl ?_
  intro x y hx hy
  rw [Bitmap.toSpec_get]
  exact get_combine_sourceBitmap hp hx hy

/-- C5 transfers the same result to any packed region decoding to the source.
The input and output can have different padding bits. -/
theorem combine_packed_sourceBitmap {p : Page} (hp : canPaint p = true)
    {src : Bitmap} (hs : src.toSpec = sourceBitmap p) :
    ((Bitmap.alloc p.bitmap.width p.bitmap.height p.defaultPixel).combine
      src 0 0 (pageRegion p).op).toSpec = p.bitmap.toSpec := by
  rw [Bitmap.c5_combine, Bitmap.toSpec_alloc, hs, combine_sourceBitmap hp]

end JBIG2.Encode.RoundTrip
