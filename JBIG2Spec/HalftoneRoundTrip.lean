import JBIG2Encode.Halftone
import JBIG2Spec.GenericRoundTrip
import JBIG2Spec.MmrEquiv

/-!
# Round trips: pattern dictionaries, grey-scale images and halftone regions

Plan.md §4 (C10), §5.3 (reference encoders). T.88 (08/2018 numbering, `docs/standard.md`):
6.7.5 and Table 27 (pattern dictionary), Annex C (C.5, Table C.4: grey-scale image), 6.6.5 and
Table 23 (halftone region). The specification decoders (`JBIG2Spec/PatternDict.lean`,
`JBIG2Spec/GrayScale.lean`, `JBIG2Spec/Halftone.lean`) invert the reference encoders of
`JBIG2Encode/Halftone.lean`.

* **Gray code** (pure): bit `j` of `gray v = v XOR (v >> 1)` is `bit j v XOR bit (j+1) v`
  (`testBit_gray`), so the spec's `ungray` turns the coded planes back into the true bit planes
  (`ungray_codedPlanes`) and `values` adds them up to `v` (`values_ungray`).
* **Arithmetic planes**: the planes' `(context, decision)` pairs in sequence; the decision-level
  generic round trip `JBIG2.Spec.GenericRoundTrip.decode_encode` (any start state and contexts)
  applied plane after plane, split with `decodeMany_split` (`arithPlanes_encode`), then C1
  (`MQRoundTrip.roundTripFresh`) for the one MQ stream.
* **MMR planes**: C7's `c7_mmr_spec_roundTrip_tail` (EOFB after each plane) plane after plane
  (`mmrPlanes_encode`).

Headlines: `grayScale_roundTrip`, `patternDict_roundTrip`, `halftone_roundTrip`.
-/

namespace JBIG2.Spec.HalftoneRoundTrip

open JBIG2.Spec (Bitmap)
open JBIG2.Spec.MQ (State Contexts decodeMany)
open JBIG2.Encode.Halftone

/-! ## Gray code and bit planes -/

/-- Bit `j` of the Gray code is bit `j` XOR bit `j + 1` of the value. -/
theorem testBit_gray (v j : Nat) : (gray v).testBit j = (v.testBit j ^^ v.testBit (j + 1)) := by
  simp only [gray, Nat.testBit_xor, Nat.testBit_shiftRight, Nat.add_comm 1 j]

/-- True bit plane `j` of a `w × h` image. -/
def truePlane (w h : Nat) (vals : List (List Nat)) (j : Nat) : Bitmap :=
  Bitmap.ofFn w h fun x y => (cell vals x y).testBit j

/-- C.5 step 3 b on the encoder's planes: true plane `j + 1` XOR coded plane `j` is true
plane `j`. -/
theorem xorPlane_coded (w h : Nat) (vals : List (List Nat)) (j : Nat) :
    GrayScale.xorPlane w h (truePlane w h vals (j + 1)) (codedPlane w h vals j) =
      truePlane w h vals j := by
  unfold GrayScale.xorPlane truePlane codedPlane
  refine Bitmap.ext (Bitmap.wf_ofFn _ _ _) (Bitmap.wf_ofFn _ _ _) rfl rfl ?_
  intro x y hx hy
  change x < w at hx
  change y < h at hy
  simp only [Bitmap.get_ofFn]
  simp only [hx, hy, and_self, decide_true, Bool.true_and, testBit_gray]
  cases (cell vals x y).testBit j <;> cases (cell vals x y).testBit (j + 1) <;> rfl

/-- Gray decoding below a known true plane `n`. -/
theorem ungray_some (w h : Nat) (vals : List (List Nat)) : ∀ n : Nat,
    GrayScale.ungray w h (some (truePlane w h vals n))
        ((List.range n).reverse.map (codedPlane w h vals)) =
      (List.range n).reverse.map (truePlane w h vals)
  | 0 => by simp [GrayScale.ungray]
  | n + 1 => by
    simp only [List.range_succ, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.singleton_append, List.map_cons, GrayScale.ungray]
    rw [xorPlane_coded, ungray_some w h vals n]

/-- **Gray decoding inverts the Gray coding**: for values below `2 ^ k`, `ungray` of the `k`
coded planes (most significant first) is the `k` true planes. -/
theorem ungray_codedPlanes (w h : Nat) (vals : List (List Nat)) (k : Nat)
    (hb : ∀ x y, x < w → y < h → cell vals x y < 2 ^ k) :
    GrayScale.ungray w h none ((List.range k).reverse.map (codedPlane w h vals)) =
      (List.range k).reverse.map (truePlane w h vals) := by
  cases k with
  | zero => simp [GrayScale.ungray]
  | succ m =>
    have htop : codedPlane w h vals m = truePlane w h vals m := by
      unfold truePlane codedPlane
      refine Bitmap.ext (Bitmap.wf_ofFn _ _ _) (Bitmap.wf_ofFn _ _ _) rfl rfl ?_
      intro x y hx hy
      change x < w at hx
      change y < h at hy
      simp only [Bitmap.get_ofFn]
      simp only [hx, hy, and_self, decide_true, Bool.true_and, testBit_gray,
        Nat.testBit_lt_two_pow (hb x y hx hy), Bool.xor_false]
    simp only [List.range_succ, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.singleton_append, List.map_cons, GrayScale.ungray]
    rw [htop, ungray_some w h vals m]

/-- The value of the true planes `s, s+1, …, s+k−1` (least significant first) at a pixel
inside the image: bits `s … s+k−1` of the value. -/
theorem value_truePlanes (w h : Nat) (vals : List (List Nat)) {x y : Nat} (hx : x < w)
    (hy : y < h) : ∀ k s : Nat,
    GrayScale.value ((List.range' s k).map (truePlane w h vals)) x y =
      (cell vals x y >>> s) % 2 ^ k
  | 0, s => by simp [GrayScale.value, Nat.mod_one]
  | k + 1, s => by
    simp only [List.range'_succ, List.map_cons, GrayScale.value,
      value_truePlanes w h vals hx hy k (s + 1)]
    simp only [truePlane, Bitmap.get_ofFn, hx, hy, and_self, decide_true, Bool.true_and]
    generalize cell vals x y = v
    rw [Nat.shiftRight_add, Nat.pow_succ', Nat.mod_mul, Nat.shiftRight_eq_div_pow _ 1,
      Nat.pow_one]
    have : v.testBit s = (v >>> s).testBit 0 := by rw [Nat.testBit_shiftRight, Nat.add_zero]
    rw [this, Nat.testBit_zero]
    have h2 : (v >>> s) % 2 < 2 := Nat.mod_lt _ (by decide)
    by_cases h : (v >>> s) % 2 = 1
    · simp [h]
    · have : (v >>> s) % 2 = 0 := by omega
      simp [this]

/-- A list of `h` rows of `w` values is the table of its cells. -/
theorem table_cell (w h : Nat) (vals : List (List Nat)) (hl : vals.length = h)
    (hr : ∀ row ∈ vals, row.length = w) :
    ((List.range h).map fun y => (List.range w).map fun x => cell vals x y) = vals := by
  apply List.ext_getElem (by simp [hl])
  intro y h1 h2
  simp only [List.getElem_map, List.getElem_range]
  have hrow := hr _ (List.getElem_mem h2)
  apply List.ext_getElem (by simp [hrow])
  intro x h3 h4
  simp [cell, List.getD_eq_getElem?_getD, h2, h4]

/-- A well-shaped grey-scale image for parameters `p`: `GSH` rows of `GSW` values, each below
`2 ^ GSBPP`. -/
def Shaped (p : GrayScale.Params) (vals : List (List Nat)) : Prop :=
  vals.length = p.height ∧ (∀ row ∈ vals, row.length = p.width) ∧
    ∀ x y, x < p.width → y < p.height → cell vals x y < 2 ^ p.bpp

/-- With arithmetic coding, every value the skip mask marks is 0 (vacuous for MMR, which
ignores the mask, and without a mask). -/
def SkipZeroVals (p : GrayScale.Params) (vals : List (List Nat)) : Prop :=
  p.mmr = false → ∀ x y, x < p.width → y < p.height → Generic.skipAt p.skip x y = true →
    cell vals x y = 0

/-- **The Gray step of C.5 inverts the encoder's planes**: `values (ungray (codedPlanes))` is
the image. -/
theorem values_ungray (p : GrayScale.Params) (vals : List (List Nat)) (hs : Shaped p vals) :
    GrayScale.values p.width p.height (GrayScale.ungray p.width p.height none (codedPlanes p vals))
      = vals := by
  obtain ⟨hl, hr, hb⟩ := hs
  unfold codedPlanes GrayScale.values
  rw [ungray_codedPlanes _ _ _ _ hb, ← List.map_reverse, List.reverse_reverse,
    List.range_eq_range']
  conv => rhs; rw [← table_cell p.width p.height vals hl hr]
  apply List.map_congr_left
  intro y hy
  apply List.map_congr_left
  intro x hx
  simp only [List.mem_range] at hx hy
  rw [value_truePlanes _ _ _ hx hy, Nat.shiftRight_zero]
  exact Nat.mod_eq_of_lt (hb x y hx hy)

/-! ## The coded planes -/

/-- **Arithmetic planes**: if the MQ decoder returns the decisions of the planes' pairs (in
sequence) for their contexts, `arithPlanes` decodes the planes, leaving the coder where
`decodeMany` does. -/
theorem arithPlanes_encode (gp : Generic.Params) (hv : (Generic.validate gp).isSome) :
    ∀ (planes : List Bitmap),
      (∀ b ∈ planes, b.WF ∧ b.width = gp.width ∧ b.height = gp.height ∧
        GenericRoundTrip.SkipZero gp b) →
      ∀ (s : State) (cxs : Contexts),
      (decodeMany s cxs ((planes.flatMap (Encode.Generic.encode gp)).map (·.1))).1 =
        (planes.flatMap (Encode.Generic.encode gp)).map (·.2) →
      GrayScale.arithPlanes gp planes.length s cxs =
        some (planes, (decodeMany s cxs ((planes.flatMap (Encode.Generic.encode gp)).map (·.1))).2)
  | [], _, s, cxs, _ => by simp [GrayScale.arithPlanes, decodeMany]
  | b :: bs, hb, s, cxs, hd => by
    rw [List.flatMap_cons] at hd ⊢
    obtain ⟨h1, h2, h3⟩ := GenericRoundTrip.decodeMany_split s cxs _ _ hd
    obtain ⟨wf, hw, hh, hs⟩ := hb b List.mem_cons_self
    have e1 := GenericRoundTrip.decode_encode hv wf hw hh hs s cxs h1
    have e2 := arithPlanes_encode gp hv bs (fun b h => hb b (List.mem_cons_of_mem _ h)) _ _ h2
    simp only [List.length_cons, GrayScale.arithPlanes, e1, e2, h3]

/-- **MMR planes**: one MMR bitmap with EOFB per plane, followed by any bytes `tail`, decodes to
the planes and the bits of `tail`. -/
theorem mmrPlanes_encode (w h : Nat) :
    ∀ (planes : List Bitmap), (∀ b ∈ planes, b.WF ∧ b.width = w ∧ b.height = h) →
      ∀ tail : List UInt8,
      GrayScale.mmrPlanes w h planes.length
          (bitsOfList (planes.flatMap (fun pl => Encode.Mmr.encodeBytes pl true) ++ tail)) =
        some (planes, bitsOfList tail)
  | [], _, tail => by simp [GrayScale.mmrPlanes]
  | b :: bs, hb, tail => by
    obtain ⟨wf, hw, hh⟩ := hb b List.mem_cons_self
    have e1 := MmrEquiv.c7_mmr_spec_roundTrip_tail b wf true
      (bs.flatMap (fun pl => Encode.Mmr.encodeBytes pl true) ++ tail) (Or.inl rfl)
    rw [hw, hh] at e1
    have e2 := mmrPlanes_encode w h bs (fun b h => hb b (List.mem_cons_of_mem _ h)) tail
    simp only [List.flatMap_cons, List.append_assoc, List.length_cons, GrayScale.mmrPlanes, e1,
      e2]

/-- The encoder's coded planes are GSBPP well-formed `GSW × GSH` bitmaps. -/
theorem codedPlanes_props (p : GrayScale.Params) (vals : List (List Nat)) :
    (codedPlanes p vals).length = p.bpp ∧
      ∀ b ∈ codedPlanes p vals, b.WF ∧ b.width = p.width ∧ b.height = p.height := by
  refine ⟨by simp [codedPlanes], ?_⟩
  intro b hb
  simp only [codedPlanes, List.mem_map] at hb
  obtain ⟨j, -, rfl⟩ := hb
  exact ⟨Bitmap.wf_ofFn _ _ _, rfl, rfl⟩

/-- Table C.4's parameters pass `Spec.Generic.validate` for GSTEMPLATE ≤ 3. -/
theorem genericParams_valid (p : GrayScale.Params) (ht : p.template < 4) :
    (Generic.validate (GrayScale.genericParams p)).isSome := by
  obtain ⟨mmr, skip, bpp, w, h, t⟩ := p
  simp only at ht
  have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
  unfold Generic.validate
  rcases this with rfl | rfl | rfl | rfl <;>
    simp [GrayScale.genericParams, GrayScale.atPixels, Generic.Template.ofFlags,
      Generic.Template.offsets, Generic.ATAdmissible, Generic.Causal]

/-- **Grey-scale round trip** (Annex C): for a well-shaped image (`GSH` rows of `GSW` values
below `2 ^ GSBPP`) whose skipped values are 0 (arithmetic coding with USESKIP), and a valid
GSTEMPLATE when GSMMR = 0, the specification decodes the reference encoding to the image. -/
theorem grayScale_roundTrip {p : GrayScale.Params} (ht : p.mmr = false → p.template < 4)
    {vals : List (List Nat)} (hs : Shaped p vals) (hskip : SkipZeroVals p vals) :
    GrayScale.decode p (encodeGrayScale p vals) = some vals := by
  obtain ⟨hlen, hpl⟩ := codedPlanes_props p vals
  have hc : GrayScale.codedPlanes p (encodeGrayScale p vals) = some (codedPlanes p vals) := by
    unfold GrayScale.codedPlanes encodeGrayScale
    cases hm : p.mmr
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hv := genericParams_valid p (ht hm)
      generalize hgp : GrayScale.genericParams p = gp at hv ⊢
      have hsz : ∀ b ∈ codedPlanes p vals, b.WF ∧ b.width = gp.width ∧ b.height = gp.height ∧
          GenericRoundTrip.SkipZero gp b := by
        intro b hb
        obtain ⟨wf, hw, hh⟩ := hpl b hb
        subst hgp
        refine ⟨wf, hw, hh, ?_⟩
        intro x y hx hy hsk
        simp only [codedPlanes, List.mem_map] at hb
        obtain ⟨j, -, rfl⟩ := hb
        simp only [GrayScale.genericParams] at hx hy hsk
        simp only [codedPlane, Bitmap.get_ofFn, hskip hm x y hx hy hsk]
        simp [gray]
      have c1 := MQRoundTrip.roundTripFresh (Generic.contextCount gp)
        ((codedPlanes p vals).flatMap (Encode.Generic.encode gp))
      unfold MQ.decodeFresh at c1
      have := arithPlanes_encode gp hv _ hsz _ _ c1
      rw [hlen] at this
      rw [this]
      rfl
    · simp only [↓reduceIte]
      have := mmrPlanes_encode p.width p.height (codedPlanes p vals) hpl []
      rw [hlen, List.append_nil] at this
      rw [this]
      rfl
  unfold GrayScale.decode
  rw [hc]
  simp only [Option.map_some, values_ungray p vals hs]

/-! ## Skipped values and halftone regions -/

/-- `zeroSkipped` is well shaped when the values inside the image are below `2 ^ GSBPP`, and its
skipped values are 0. -/
theorem zeroSkipped_ok (p : GrayScale.Params) (vals : List (List Nat))
    (hb : ∀ x y, x < p.width → y < p.height → cell vals x y < 2 ^ p.bpp) :
    Shaped p (zeroSkipped p vals) ∧ SkipZeroVals p (zeroSkipped p vals) := by
  have hcell : ∀ x y, x < p.width → y < p.height → cell (zeroSkipped p vals) x y =
      if !p.mmr && Generic.skipAt p.skip x y then 0 else cell vals x y := by
    intro x y hx hy
    simp [cell, zeroSkipped, List.getD_eq_getElem?_getD, hx, hy]
  refine ⟨⟨by simp [zeroSkipped], ?_, ?_⟩, ?_⟩
  · intro row hrow
    simp only [zeroSkipped, List.mem_map] at hrow
    obtain ⟨y, -, rfl⟩ := hrow
    simp
  · intro x y hx hy
    rw [hcell x y hx hy]
    split
    · exact Nat.two_pow_pos _
    · exact hb x y hx hy
  · intro hm x y hx hy hsk
    rw [hcell x y hx hy]
    simp [hm, hsk]

/-- **Halftone region round trip** (6.6.5): for at least one pattern, a valid HTEMPLATE when
HMMR = 0 and grid values below HNUMPATS, the specification decodes the reference encoding to
the region the patterns of the grid image render (skipped cells taken as 0, `gridValues`). -/
theorem halftone_roundTrip (p : Halftone.Params) (pats : List Bitmap) (hn : 0 < pats.length)
    (ht : p.mmr = false → p.template < 4) (vals : List (List Nat))
    (hb : ∀ x y, x < p.gridWidth → y < p.gridHeight → cell vals x y < pats.length) :
    Halftone.decode p pats (encodeHalftone p pats vals) =
      Halftone.renderRows p pats 0 (gridValues p pats.length vals)
        (Bitmap.new p.width p.height p.defPixel) := by
  have hb' : ∀ x y, x < (Halftone.grayParams p pats.length).width →
      y < (Halftone.grayParams p pats.length).height →
      cell vals x y < 2 ^ (Halftone.grayParams p pats.length).bpp := fun x y hx hy =>
    Nat.lt_of_lt_of_le (hb x y hx hy) (GrayScale.le_two_pow_ceilLog2 _)
  obtain ⟨hs, hz⟩ := zeroSkipped_ok _ vals hb'
  have hg := grayScale_roundTrip (p := Halftone.grayParams p pats.length) ht hs hz
  unfold Halftone.decode encodeHalftone gridValues
  simp only [Nat.ne_of_gt hn, ↓reduceIte]
  rw [hg]

/-! ## Pattern dictionaries -/

/-- The collective bitmap's width. -/
theorem collectiveOf_width (p : PatternDict.Params) (pats : List Bitmap) :
    (collectiveOf p pats).width = p.collectiveWidth := rfl

/-- The collective bitmap's height. -/
theorem collectiveOf_height (p : PatternDict.Params) (pats : List Bitmap) :
    (collectiveOf p pats).height = p.height := rfl

/-- Cutting pattern `g` out of the collective bitmap gives pattern `g` back. -/
theorem cut_collectiveOf (p : PatternDict.Params) (hw : 0 < p.width) (pats : List Bitmap)
    (hpats : ∀ b ∈ pats, b.WF ∧ b.width = p.width ∧ b.height = p.height) (g : Nat)
    (hg : g < pats.length) (hc : pats.length = p.count) :
    PatternDict.cut p (collectiveOf p pats) g = pats[g] := by
  obtain ⟨wf, hbw, hbh⟩ := hpats _ (List.getElem_mem hg)
  apply Bitmap.ext (Bitmap.wf_ofFn _ _ _) wf hbw.symm hbh.symm
  intro x y hx hy
  change x < p.width at hx
  change y < p.height at hy
  simp only [Bitmap.get_ofFn]
  have hlt : p.width * g + x < p.collectiveWidth := by
    have : p.width * (g + 1) ≤ p.width * p.count := Nat.mul_le_mul_left _ (by omega)
    simp only [PatternDict.Params.collectiveWidth]
    rw [Nat.mul_succ] at this
    omega
  simp only [hx, hy, and_self, decide_true, Bool.true_and, collectiveOf, Bitmap.get_ofFn, hlt]
  rw [Nat.mul_add_div hw, Nat.div_eq_of_lt hx, Nat.add_zero, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hx]
  simp [List.getD_eq_getElem?_getD, hg]

/-- **Pattern dictionary round trip** (6.7.5): GRAYMAX + 1 well-formed `HDPW × HDPH` patterns,
HDPW ≥ 1 (any value, also above 128), a valid HDTEMPLATE when HDMMR = 0: the specification
decodes the reference encoding to the patterns. -/
theorem patternDict_roundTrip (p : PatternDict.Params) (hw : 0 < p.width)
    (ht : p.mmr = false → p.template < 4) (pats : List Bitmap) (hc : pats.length = p.count)
    (hpats : ∀ b ∈ pats, b.WF ∧ b.width = p.width ∧ b.height = p.height) :
    PatternDict.decode p (encodePatternDict p pats) = some pats := by
  have hcoll : PatternDict.collective p (encodePatternDict p pats) =
      some (collectiveOf p pats) := by
    unfold PatternDict.collective encodePatternDict
    cases hm : p.mmr
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact GenericRoundTrip.c6_generic_roundTrip
        (PatternDict.genericParams_valid p hw (ht hm)) (Bitmap.wf_ofFn _ _ _) rfl rfl
        (GenericRoundTrip.skipZero_none rfl _)
    · simp only [↓reduceIte]
      have := MmrEquiv.c7_mmr_spec_roundTrip (collectiveOf p pats) (Bitmap.wf_ofFn _ _ _) true
      rw [collectiveOf_width, collectiveOf_height] at this
      rw [this]
  unfold PatternDict.decode
  rw [hcoll]
  simp only [Option.map_some, Option.some.injEq]
  apply List.ext_getElem (by simp [hc])
  intro g h1 h2
  simp only [List.getElem_map, List.getElem_range]
  exact cut_collectiveOf p hw pats hpats g h2 hc

end JBIG2.Spec.HalftoneRoundTrip
