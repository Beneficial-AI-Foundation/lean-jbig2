import JBIG2Encode.Encode
import JBIG2Spec.TextRoundTrip

/-!
# C12: one-symbol text region

Plan.md §§4–5, T.88 (08/2018) 6.4.5, 7.4.3 and 8.2.
The page encoder places symbol zero once at the top-left corner. The
initial and first strip deltas cancel. Inside this region the combination
operator is OR on white, independent of the page's external operator.
-/

namespace JBIG2.Encode.RoundTrip

/-- One strip and a single instance with a zero-bit symbol ID. -/
def textPlan : Text.Plan :=
  { dt0 := 1, strips := [{ dt := 1, insts := [{ s := 0, t := 0, id := 0 }] }] }

/-- The arithmetic bytes following the text region header. -/
def textPayload (ri : RegionInfo) (src : Spec.Bitmap) : List UInt8 :=
  Text.encodeArithBytes (Spec.Text.Params.ofHeader (textHeader ri) [src] 0) textPlan

/-- Separate the serialized header and the encoded arithmetic stream. -/
theorem textData_eq (ri : RegionInfo) (src : Spec.Bitmap) :
    textData ri src = serTextRegionHeader (textHeader ri) ++ textPayload ri src := rfl

/-- All deltas are encodable, the instance count is one and ID zero fits. -/
theorem textPlan_valid (ri : RegionInfo) (src : Spec.Bitmap) :
    textPlan.valid (Spec.Text.Params.ofHeader (textHeader ri) [src] 0) = true := by
  rfl

/-- The encoded placement copies the whole symbol, with no clipping or refinement. -/
theorem textPlan_compose {ri : RegionInfo} {src : Spec.Bitmap} (wf : src.WF)
    (hw : src.width = ri.width) (hh : src.height = ri.height) :
    Text.compose (Spec.Text.Params.ofHeader (textHeader ri) [src] 0) textPlan = src := by
  change (Spec.Bitmap.new ri.width ri.height false).combine src 0 0 .or = src
  rw [← hw, ← hh]
  apply Spec.Bitmap.ext (Spec.Bitmap.wf_ofFn _ _ _) wf rfl rfl
  intro x y hx hy
  change x < src.width at hx
  change y < src.height at hy
  simp [Spec.Bitmap.get_ofFn, Spec.Bitmap.get_new, Spec.Bitmap.Covers,
    Spec.Bitmap.getI, CombOp.apply, hx, hy]

/-- The arithmetic data of the encoder's text segment decodes exactly to its
single dictionary symbol for any matching well-formed source. -/
theorem textPayload_roundTrip {ri : RegionInfo} {src : Spec.Bitmap} (wf : src.WF)
    (hw : src.width = ri.width) (hh : src.height = ri.height) :
    Spec.Text.decodeArithFresh (Spec.Text.Params.ofHeader (textHeader ri) [src] 0)
      (textPayload ri src) = some src := by
  unfold textPayload
  rw [Spec.TextRoundTrip.text_roundTrip (textPlan_valid ri src), textPlan_compose wf hw hh]

/-- Removing the serialized header from the complete segment data leaves a
stream that reconstructs the source, including its dimensions. -/
theorem textData_roundTrip {ri : RegionInfo} {src : Spec.Bitmap} (wf : src.WF)
    (hw : src.width = ri.width) (hh : src.height = ri.height) :
    Spec.Text.decodeArithFresh (Spec.Text.Params.ofHeader (textHeader ri) [src] 0)
      ((textData ri src).drop (serTextRegionHeader (textHeader ri)).length) = some src := by
  rw [textData_eq, List.drop_left]
  exact textPayload_roundTrip wf hw hh

end JBIG2.Encode.RoundTrip
