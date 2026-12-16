import JBIG2.GenericSegment
import JBIG2.RefineSegment
import JBIG2Spec.GenericEquiv
import JBIG2Spec.MmrEquiv
import JBIG2Spec.RefineEquiv
import JBIG2Spec.CombineEquiv

/-!
# Generic and refinement segment specifications

Plan.md §§4–5, C11. T.88 (08/2018) 6.2, 6.3, 7.2.7, 7.4.6–7 and 8.2.
The segment stages share structural parsing and limit checks with the control
procedure. The coded bodies run on the list-based specifications. C6–C8 give
agreement on pixels and the full error record, including absolute byte offsets.
-/

namespace JBIG2.Spec

open MQEquiv (segment init_sim freshContexts_rel)

private def finishMQ (result : Option Bitmap) (stage : Stage) (offset template : Nat) :
    Except Error Bitmap :=
  match result with
  | none => .error (Error.malformed stage offset template 1)
  | some b => .ok b

/-- An arithmetic generic region with fresh contexts and no skip bitmap (7.4.6). -/
def decodeGenericMQ (L : Limits) (hdr : GenericRegionHeader) (r : Reader) :
    Except Error Bitmap := do
  if hdr.flags.mmr then throw (Error.unsupported .generic r.pos 0 2)
  checkBitmapSize L hdr.region.width hdr.region.height .generic r.pos
  let p : Generic.Params :=
    { width := hdr.region.width, height := hdr.region.height, gbTemplate := hdr.flags.template,
      ext := hdr.flags.effectiveExt, tpgdon := hdr.flags.tpgdon, atPixels := hdr.atPixels }
  finishMQ (Generic.decodeFresh p (segment r.data r.pos r.stop)) .generic r.pos hdr.flags.template

/-- MMR (6.2.6), translating offsets relative to the bit list to absolute byte positions. -/
def decodeGenericMMR (L : Limits) (w h : Nat) (r : Reader) : Except Error Bitmap := do
  checkBitmapSize L w h .mmr r.pos
  match Mmr.decode w h (BitReader.ofReader r .mmr).remBits with
  | .error e => throw { e with offset := e.offset + r.pos }
  | .ok (b, _) => pure b

/-- An unknown-length generic region requires EOFB at the end of the MMR data. -/
private def decodeTerminatedMMR (L : Limits) (w h : Nat) (r : Reader) : Except Error Bitmap := do
  checkBitmapSize L w h .mmr r.pos
  match Mmr.decodeTerminated w h (BitReader.ofReader r .mmr).remBits with
  | .error e => throw { e with offset := e.offset + r.pos }
  | .ok (b, _) => pure b

/-- Generic segment (7.4.6). The trailing row count in an unknown-length segment
replaces the declared height and is excluded from the coded payload. -/
def decodeGenericSegment (L : Limits) (data : Reader) (unknownLength : Bool) :
    Except Error (RegionInfo × Bitmap) := do
  let (hdr, r) ← parseGenericRegionHeader data
  hdr.flags.checkMMR data
  let (hdr, coded) ←
    if unknownLength then do
      let (rows, coded) ← splitRowCount r
      if rows > hdr.region.height then
        throw (Error.malformed r.stage coded.stop rows hdr.region.height)
      pure ({ hdr with region := { hdr.region with height := rows } }, coded)
    else pure (hdr, r)
  let b ←
    if hdr.flags.mmr then
      if unknownLength then do
        let body ← coded.subReader (coded.remaining - 2)
        decodeTerminatedMMR L hdr.region.width hdr.region.height body
      else decodeGenericMMR L hdr.region.width hdr.region.height coded
    else decodeGenericMQ L hdr coded
  pure (hdr.region, b)

/-- Source of GRREFERENCE (7.4.7.4) in the specification's control state. -/
inductive RefineReference where
  /-- A previously decoded intermediate region. -/
  | region (info : RegionInfo) (bitmap : Bitmap)
  /-- The part of the current page under the region. -/
  | page (bitmap : Bitmap) (fillBelow : Bool := false)

/-- The page under a refinement (7.4.7.4, 8.2). Within page width, unallocated rows
read the supplied fill. This is the page default for unknown height, zero otherwise. -/
def pageArea (p : Bitmap) (ri : RegionInfo) (fillBelow : Bool := false) : Bitmap :=
  Bitmap.ofFn ri.width ri.height fun i j =>
    if ri.x + i < p.width then
      if ri.y + j < p.height then p.get (ri.x + i) (ri.y + j) else fillBelow
    else false

/-- Decode a refinement body with the supplied reference and signed offsets (6.3). -/
def decodeRefineMQ (L : Limits) (hdr : RefineRegionHeader) (reference : Bitmap)
    (dx dy : Int) (r : Reader) : Except Error Bitmap := do
  checkBitmapSize L hdr.region.width hdr.region.height .refine r.pos
  let p : Refine.Params :=
    { width := hdr.region.width, height := hdr.region.height, grTemplate := hdr.flags.template,
      reference, refDX := dx, refDY := dy, tpgron := hdr.flags.tpgron, atPixels := hdr.atPixels }
  finishMQ (Refine.decodeFresh p (segment r.data r.pos r.stop)) .refine r.pos hdr.flags.template

/-- Refinement segment (7.4.7). Crop a page reference with its initial pixels.
Lenient mode permits operator and geometry mismatches. -/
def decodeRefineSegment (L : Limits) (data : Reader) (ref : RefineReference)
    (lenient : Bool := false) : Except Error (RegionInfo × Bitmap) := do
  let (hdr, r) ← parseRefineRegionHeader data
  let ri := hdr.region
  let (reference, dx, dy) ← match ref with
    | .region rri b =>
      match regionMismatch ri rri with
      | none => pure (b, (0 : Int), (0 : Int))
      | some k =>
        if lenient then pure (b, (rri.x : Int) - ri.x, (rri.y : Int) - ri.y)
        else throw (Error.malformed .refine data.pos k 3)
    | .page p fillBelow => do
      if ri.op ≠ .replace && !lenient then
        throw (Error.malformed .refine data.pos ri.op.toNat 2)
      checkBitmapSize L ri.width ri.height .refine data.pos
      pure (pageArea p ri fillBelow, (0 : Int), (0 : Int))
  let b ← decodeRefineMQ L hdr reference dx dy r
  pure (ri, b)

end JBIG2.Spec

/-- Abstract the selected reference while retaining all intermediate region metadata. -/
def JBIG2.RefineReference.toSpec : JBIG2.RefineReference → JBIG2.Spec.RefineReference
  | .region ri b => .region ri b.toSpec
  | .page p fillBelow => .page p.toSpec fillBelow

namespace JBIG2.Spec

open MQEquiv (segment init_sim freshContexts_rel)

/-- C7 for an MMR payload with absolute errors and the initial size check. -/
theorem decodeGenericMMR_eq (L : Limits) (w h : Nat) (r : Reader) :
    (JBIG2.Mmr.decode L w h r).map (fun x => x.1.toSpec) = decodeGenericMMR L w h r := by
  unfold decodeGenericMMR
  cases hc : checkBitmapSize L w h .mmr r.pos with
  | error e => unfold JBIG2.Mmr.decode; rw [hc]; rfl
  | ok u =>
    cases u
    have he := MmrEquiv.c7_mmr_fast_eq L w h r hc
    generalize JBIG2.Mmr.decode L w h r = X at he ⊢
    generalize Mmr.decode w h (BitReader.ofReader r .mmr).remBits = Y at he ⊢
    cases X <;> cases Y
    · exact congrArg Except.error he
    · exact False.elim he
    · exact False.elim he
    · exact congrArg Except.ok he.1

private theorem decodeTerminatedMMR_eq (L : Limits) (w h : Nat) (r : Reader) :
    (JBIG2.Mmr.decodeTerminated L w h r).map (fun x => x.1.toSpec) =
      decodeTerminatedMMR L w h r := by
  unfold decodeTerminatedMMR
  cases hc : checkBitmapSize L w h .mmr r.pos with
  | error e => unfold JBIG2.Mmr.decodeTerminated; rw [hc]; rfl
  | ok u =>
    cases u
    have he := MmrEquiv.c7_mmr_fast_eq_terminated L w h r hc
    generalize JBIG2.Mmr.decodeTerminated L w h r = X at he ⊢
    generalize Mmr.decodeTerminated w h (BitReader.ofReader r .mmr).remBits = Y at he ⊢
    cases X <;> cases Y
    · exact congrArg Except.error he
    · exact False.elim he
    · exact False.elim he
    · exact congrArg Except.ok he.1

/-- C6 for the arithmetic generic payload including parameter validation errors. -/
theorem decodeGenericMQ_eq (L : Limits) (hdr : GenericRegionHeader) (r : Reader) :
    (JBIG2.Generic.decodeRegion L hdr r).map (fun x => x.1.toSpec) =
      decodeGenericMQ L hdr r := by
  let p := JBIG2.Generic.Params.ofHeader hdr
  have he : (JBIG2.Generic.decode p (JBIG2.MQ.Dec.ofReader r
      (JBIG2.MQ.freshContexts (JBIG2.Generic.contextCount p)))).map (fun x => x.1.toSpec) =
      Generic.decodeFresh p.toSpec (segment r.data r.pos r.stop) :=
    GenericEquiv.c6_generic_fast_eq p (init_sim r.data r.pos r.stop _ _ (freshContexts_rel _))
  unfold JBIG2.Generic.decodeRegion decodeGenericMQ
  cases hdr.flags.mmr with
  | true => rfl
  | false =>
    simp only [bind, Except.bind, pure, Except.pure, Bool.false_eq_true, ↓reduceIte]
    have hw : (JBIG2.Generic.Params.ofHeader hdr).width = hdr.region.width := rfl
    have hh : (JBIG2.Generic.Params.ofHeader hdr).height = hdr.region.height := rfl
    rw [hw, hh]
    cases checkBitmapSize L hdr.region.width hdr.region.height .generic r.pos with
    | error => rfl
    | ok =>
      change _ = finishMQ (Generic.decodeFresh p.toSpec _) _ _ _
      rw [← he]
      unfold p
      cases JBIG2.Generic.decode (JBIG2.Generic.Params.ofHeader hdr)
          (JBIG2.MQ.Dec.ofReader r (JBIG2.MQ.freshContexts
            (JBIG2.Generic.contextCount (JBIG2.Generic.Params.ofHeader hdr)))) <;> rfl

/-- C8 for the refinement payload with any reference, offsets and size. -/
theorem decodeRefineMQ_eq (L : Limits) (hdr : RefineRegionHeader) (b : JBIG2.Bitmap)
    (dx dy : Int) (r : Reader) :
    (JBIG2.Refine.decodeRegion L hdr b dx dy r).map (fun x => x.1.toSpec) =
      decodeRefineMQ L hdr b.toSpec dx dy r := by
  let p := JBIG2.Refine.Params.ofHeader hdr b dx dy
  have he : (JBIG2.Refine.decode p (JBIG2.MQ.Dec.ofReader r
      (JBIG2.MQ.freshContexts (JBIG2.Refine.contextCount p)))).map (fun x => x.1.toSpec) =
      Refine.decodeFresh p.toSpec (segment r.data r.pos r.stop) :=
    RefineEquiv.c8_refine_fast_eq p (init_sim r.data r.pos r.stop _ _ (freshContexts_rel _))
  unfold JBIG2.Refine.decodeRegion decodeRefineMQ
  simp only [bind, Except.bind, pure, Except.pure]
  have hw : (JBIG2.Refine.Params.ofHeader hdr b dx dy).width = hdr.region.width := rfl
  have hh : (JBIG2.Refine.Params.ofHeader hdr b dx dy).height = hdr.region.height := rfl
  rw [hw, hh]
  cases checkBitmapSize L hdr.region.width hdr.region.height .refine r.pos with
  | error => rfl
  | ok =>
    change _ = finishMQ (Refine.decodeFresh p.toSpec _) _ _ _
    rw [← he]
    unfold p
    cases JBIG2.Refine.decode (JBIG2.Refine.Params.ofHeader hdr b dx dy)
        (JBIG2.MQ.Dec.ofReader r (JBIG2.MQ.freshContexts
          (JBIG2.Refine.contextCount (JBIG2.Refine.Params.ofHeader hdr b dx dy)))) <;> rfl

/-- Generic segments agree on region information, pixels and precise errors for
both coders and both conventions for the data length. -/
theorem decodeGenericSegment_eq (L : Limits) (data : Reader) (unknownLength : Bool) :
    (JBIG2.decodeGenericSegment L data unknownLength).map (fun x => (x.1, x.2.toSpec)) =
      decodeGenericSegment L data unknownLength := by
  unfold JBIG2.decodeGenericSegment decodeGenericSegment
  simp only [bind, Except.bind, pure, Except.pure]
  cases parseGenericRegionHeader data with
  | error => rfl
  | ok z =>
    obtain ⟨hdr, r⟩ := z
    simp only [GenericFlags.checkMMR]
    split
    · rfl
    cases unknownLength <;> simp only [Bool.false_eq_true, ↓reduceIte]
    case true =>
      cases splitRowCount r with
      | error => rfl
      | ok v =>
        simp only
        split
        · rfl
        · simp only [← decodeTerminatedMMR_eq, ← decodeGenericMQ_eq]
          split
          · cases v.2.subReader (v.2.remaining - 2) with
            | error => rfl
            | ok body =>
              simp only
              cases JBIG2.Mmr.decodeTerminated L hdr.region.width v.1 body <;> rfl
          · cases JBIG2.Generic.decodeRegion L
              { hdr with region := { hdr.region with height := v.1 } } v.2 <;> rfl
    · simp only [← decodeGenericMMR_eq, ← decodeGenericMQ_eq]
      split
      · cases JBIG2.Mmr.decode L hdr.region.width hdr.region.height r <;> rfl
      · cases JBIG2.Generic.decodeRegion L hdr r <;> rfl

/-- The packed crop with default fill has exactly the specified page pixels, including
when the region straddles the allocated height or extends past the right edge. -/
theorem pageArea_eq (p : JBIG2.Bitmap) (ri : RegionInfo) (fillBelow : Bool) :
    (JBIG2.pageArea p ri fillBelow).toSpec = pageArea p.toSpec ri fillBelow := by
  unfold JBIG2.pageArea pageArea
  split
  all_goals
    apply Bitmap.ext (JBIG2.Bitmap.toSpec_wf _) (Bitmap.wf_ofFn _ _ _)
      (by simp [Bitmap.ofFn]) (by simp [Bitmap.ofFn])
    intro i j hi hj
    simp only [JBIG2.Bitmap.toSpec_width, JBIG2.Bitmap.toSpec_height, JBIG2.Bitmap.width_combine,
      JBIG2.Bitmap.height_combine, JBIG2.Bitmap.width_alloc, JBIG2.Bitmap.height_alloc] at hi hj
    simp only [JBIG2.Bitmap.toSpec_get, JBIG2.Bitmap.toSpec_width, JBIG2.Bitmap.toSpec_height,
      JBIG2.Bitmap.get_combine, JBIG2.Bitmap.get_alloc, JBIG2.Bitmap.width_combine,
      JBIG2.Bitmap.height_combine, JBIG2.Bitmap.width_alloc, JBIG2.Bitmap.height_alloc,
      Bitmap.get_ofFn, hi, hj, and_self, decide_true, Bool.true_and, CombOp.apply_replace,
      Int.sub_neg, Int.sub_zero, Int.toNat_natCast, ← Int.natCast_add, Nat.add_comm i ri.x,
      Nat.add_comm j ri.y]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at *
    cases fillBelow <;> simp_all only [Bool.false_eq_true, true_and, false_and, and_true,
      Bool.and_true, not_false_eq_true]
    all_goals repeat' first | rfl | split | simp only [decide_eq_true_eq] | omega

/-- Refinement segments agree for both reference kinds and both strict and
lenient geometry checks, with page cropping justified by C5. -/
theorem decodeRefineSegment_eq (L : Limits) (data : Reader) (ref : JBIG2.RefineReference)
    (lenient : Bool) :
    (JBIG2.decodeRefineSegment L data ref lenient).map (fun x => (x.1, x.2.toSpec)) =
      decodeRefineSegment L data ref.toSpec lenient := by
  unfold JBIG2.decodeRefineSegment decodeRefineSegment
  simp only [bind, Except.bind, pure, Except.pure]
  cases parseRefineRegionHeader data with
  | error => rfl
  | ok z =>
    obtain ⟨hdr, r⟩ := z
    cases ref with
    | region ri b =>
      simp only [JBIG2.RefineReference.toSpec]
      cases regionMismatch hdr.region ri with
      | none =>
        simp only [← decodeRefineMQ_eq]
        cases JBIG2.Refine.decodeRegion L hdr b 0 0 r <;> rfl
      | some k =>
        cases lenient with
        | false => rfl
        | true =>
          simp only [↓reduceIte, ← decodeRefineMQ_eq]
          cases JBIG2.Refine.decodeRegion L hdr b ((ri.x : Int) - hdr.region.x)
            ((ri.y : Int) - hdr.region.y) r <;> rfl
    | page page fillBelow =>
      simp only [JBIG2.RefineReference.toSpec]
      split
      · rfl
      · cases checkBitmapSize L hdr.region.width hdr.region.height .refine data.pos with
        | error => rfl
        | ok =>
          simp only [← pageArea_eq, ← decodeRefineMQ_eq]
          cases JBIG2.Refine.decodeRegion L hdr
            (JBIG2.pageArea page hdr.region fillBelow) 0 0 r <;> rfl

end JBIG2.Spec
