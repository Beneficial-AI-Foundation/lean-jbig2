import JBIG2Spec.TextEquiv.Refinement
import JBIG2Spec.RefineEquiv

/-!
# Arithmetic text with refinement, C9

Plan.md §§4–5, T.88 (08/2018) 6.4.5, 6.4.11, 6.3.5.6 and Annexes A and E.
The packed context array starts with GR_stats, followed by the integer layout.
C3 supplies a frame for each integer call. To use C8, run the refinement spec
with the entire context list and with just GR_stats. Every context index is
inside GR_stats, so these runs agree and the integer slices survive unchanged.
-/

namespace JBIG2.Spec.TextEquiv.Arithmetic

open JBIG2.MQ (Dec ctxGet)
open JBIG2.Spec.MQTable (stateOf)
open JBIG2.Spec.MQEquiv (CxRel Rel segment bytein_cx)
open JBIG2.Spec.IntCodeEquiv (Regs SliceRel IntCxs sliceRel_frame decode_local cxOf
  cxRel_cxOf c3_iax_fast_eq c3_iaid_fast_eq regs_init sliceRel_fresh)
open JBIG2.Spec.Text (ArithState)
open JBIG2.Spec.MQ (Contexts)

/-- The layout of a shared stream, with `base` refinement contexts before the
thirteen integer procedures and the symbol IDs. -/
structure Layout (start base len : Nat) (d : Dec) (st : ArithState) : Prop where
  /-- Shared registers and input. -/
  regs : Regs start d st.mq
  /-- Length of GR_stats. -/
  grLen : st.gr.length = base
  /-- GR_stats occupies the prefix. -/
  gr : SliceRel d.cx 0 st.gr
  /-- Integer context lengths. -/
  iaxLen : ∀ t, (st.ints.iax t).length = 512
  /-- Shifted integer slices. -/
  iax : ∀ t, SliceRel d.cx (base + t.offset) (st.ints.iax t)
  /-- Number of symbol ID contexts. -/
  iaidLen : st.ints.iaid.length = 2 ^ len
  /-- Shifted symbol ID slice. -/
  iaid : SliceRel d.cx (base + IntDecode.iaidOffset) st.ints.iaid

variable {start base len : Nat} {d : Dec} {st : ArithState}

/-- INITDEC on the coded bytes and reset contexts at any base offset. -/
theorem layout_init (data : ByteArray) (start stop base len : Nat) :
    Layout start base len
      (Dec.init data start stop (JBIG2.MQ.freshContexts (base + IntDecode.intContextsSize len)))
      ⟨MQ.initdec (segment data start stop), IntCxs.fresh len, MQ.freshContexts base⟩ := by
  have hcx (cx : ByteArray) : (Dec.init data start stop cx).cx = cx := by
    unfold Dec.init; dsimp only; rw [bytein_cx]
  refine ⟨regs_init _ _ _ _, MQ.freshContexts_length _, ?_, fun _ => MQ.freshContexts_length _,
    fun t => ?_, MQ.freshContexts_length _, ?_⟩ <;> rw [hcx]
  · exact sliceRel_fresh _ _ base (by omega)
  · have ht := IntDecode.IAxKind.offset_add_le t
    unfold IntDecode.intContextsSize
    exact sliceRel_fresh _ _ IntDecode.iaxContexts (by
      rw [Nat.add_assoc]
      exact Nat.add_le_add_left (Nat.le_trans ht (Nat.le_add_right _ _)) _)
  · unfold IntDecode.intContextsSize
    exact sliceRel_fresh _ _ (2 ^ len) (by omega)

/-- C3 on the shifted layout preserves both the other integer slices and GR_stats. -/
theorem integer_sim (start base len : Nat) (hlen : len ≤ 63) :
    TextEquiv.SourceSim (JBIG2.Text.arithSource base len) (Text.arithSource len)
      (Layout start base len) where
  int t d st h := by
    obtain ⟨e, hr, hs, hl, hf⟩ := c3_iax_fast_eq h.regs (h.iax t) (Nat.le_of_eq (h.iaxLen t).symm)
    rw [h.iaxLen t] at hl hf
    simp only [JBIG2.Text.arithSource, Text.arithSource, IntCodeEquiv.specCall, ERel]
    refine ⟨e, hr, h.grLen, sliceRel_frame hf h.gr (.inl ?_), fun u => ?_, fun u => ?_,
      h.iaidLen, sliceRel_frame hf h.iaid (.inr ?_)⟩
    · rw [h.grLen]; omega
    · by_cases hu : u = t
      · subst hu; simpa using hl
      · simp only [hu, ↓reduceIte]; exact h.iaxLen u
    · by_cases hu : u = t
      · subst hu; simpa using hs
      simp only [hu, ↓reduceIte]
      refine sliceRel_frame hf (h.iax u) ?_
      rw [h.iaxLen u]
      have hd := IntDecode.IAxKind.offset_disjoint u t hu
      unfold IntDecode.iaxContexts at hd
      omega
    · have ht := IntDecode.IAxKind.offset_add_le t
      unfold IntDecode.iaxContexts at ht
      omega
  symbolId d st h := by
    obtain ⟨e, hr, hs, hl, hf⟩ := c3_iaid_fast_eq hlen h.regs h.iaid (Nat.le_of_eq h.iaidLen.symm)
    simp only [JBIG2.Text.arithSource, Text.arithSource, ERel]
    refine ⟨e, hr, h.grLen, sliceRel_frame hf h.gr (.inl ?_), h.iaxLen, fun u => ?_,
      hl.trans h.iaidLen, hs⟩
    · rw [h.grLen]; omega
    · refine sliceRel_frame hf (h.iax u) (.inl ?_)
      rw [h.iaxLen u]
      have hu := IntDecode.IAxKind.offset_add_le u
      unfold IntDecode.iaxContexts at hu
      omega

/-! ## Refinement on a prefix of the array -/

private structure Prefix (base : Nat) (cx : ByteArray) (full gr : Contexts) : Prop where
  size : full.length = cx.size
  len : gr.length = base
  bound : base ≤ cx.size
  front : ∀ i < base, full.get i = gr.get i
  back : ∀ i ≥ base, full.get i = stateOf (ctxGet cx i)

variable {cx : ByteArray} {full gr : Contexts}

private def Paired {α : Type} (base : Nat) (cx : ByteArray)
    (x y : α × MQ.State × Contexts) : Prop :=
  x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ Prefix base cx x.2.2 y.2.2

private theorem decision (h : Prefix base cx full gr) (s : MQ.State) {i : Nat} (hi : i < base) :
    Paired base cx (MQ.decode s full i) (MQ.decode s gr i) := by
  rw [decode_local, decode_local, h.front i hi]
  refine ⟨rfl, rfl, ?_⟩
  simp only
  refine ⟨by rw [MQ.Contexts.put_length, h.size], by rw [MQ.Contexts.put_length, h.len],
    h.bound, fun j hj => ?_, fun j hj => ?_⟩
  · by_cases e : i = j
    · subst j
      rw [MQ.Contexts.get_put_self _ _ _ (by rw [h.size]; exact Nat.lt_of_lt_of_le hi h.bound),
        MQ.Contexts.get_put_self _ _ _ (by rw [h.len]; exact hi)]
    · simp [e, h.front j hj]
  · rw [MQ.Contexts.get_put_ne _ _ _ _ (by omega), h.back j hj]

variable {rp : Refine.Params} {t : Refine.Template} {offs : Refine.Offsets}

private theorem pixels (hv : Refine.validate rp = some (t, offs)) (ht : t.contextCount ≤ base)
    (ltp : Bool) (y n x : Nat) (b : Bitmap) (s : MQ.State) (h : Prefix base cx full gr) :
    Paired base cx
      (Refine.pixelLoop offs rp.reference rp.refDX rp.refDY ltp y n x b s full)
      (Refine.pixelLoop offs rp.reference rp.refDX rp.refDY ltp y n x b s gr) := by
  induction n generalizing x b s full gr with
  | zero => exact ⟨rfl, rfl, h⟩
  | succ n ih =>
    rw [Refine.pixelLoop, Refine.pixelLoop]
    cases Refine.implicitAt rp.reference rp.refDX rp.refDY ltp x y with
    | some v => exact ih _ _ _ h
    | none =>
      have hd := decision h s (Nat.lt_of_lt_of_le (Refine.contextOf_lt_contextCount hv b x y) ht)
      simp only
      rw [hd.1, hd.2.1]
      exact ih _ _ _ hd.2.2

private theorem rows (hv : Refine.validate rp = some (t, offs)) (ht : t.contextCount ≤ base)
    (n y : Nat) (ltp : Bool) (b : Bitmap) (s : MQ.State) (h : Prefix base cx full gr) :
    Paired base cx
      (Refine.rowLoop t offs rp.reference rp.refDX rp.refDY rp.tpgron rp.width n y ltp b s full)
      (Refine.rowLoop t offs rp.reference rp.refDX rp.refDY rp.tpgron rp.width n y ltp b s gr) := by
  induction n generalizing y ltp b s full gr with
  | zero => exact ⟨rfl, rfl, h⟩
  | succ n ih =>
    have hl : Paired base cx (Refine.ltpStep t rp.tpgron ltp s full)
        (Refine.ltpStep t rp.tpgron ltp s gr) := by
      unfold Refine.ltpStep
      split
      · have hd := decision h s (Nat.lt_of_lt_of_le (Refine.sltpContext_lt t) ht)
        exact ⟨congrArg (Bool.xor ltp) hd.1, hd.2⟩
      · exact ⟨rfl, rfl, h⟩
    rw [Refine.rowLoop, Refine.rowLoop]
    simp only
    rw [hl.1, hl.2.1]
    have hp := pixels hv ht (Refine.ltpStep t rp.tpgron ltp s gr).1 y rp.width 0 b
      (Refine.ltpStep t rp.tpgron ltp s gr).2.1 hl.2.2
    rw [hp.1, hp.2.1]
    exact ih _ _ _ _ hp.2.2

private theorem refine_prefix (hp : Refine.contextCount rp ≤ base)
    (s : MQ.State) (h : Prefix base cx full gr) :
    Option.Rel (Paired base cx) (Refine.decode rp s full) (Refine.decode rp s gr) := by
  unfold Refine.decode
  unfold Refine.contextCount at hp
  cases hv : Refine.validate rp with
  | none => exact .none
  | some v =>
    obtain ⟨t, offs⟩ := v
    rw [hv] at hp
    exact .some (rows hv hp _ _ _ _ _ h)

private theorem initial_prefix (h : Layout start base len d st) :
    Prefix base d.cx (cxOf d.cx) st.gr := by
  have hc := cxRel_cxOf d.cx
  refine ⟨hc.1.symm, h.grLen, ?_, fun i hi => ?_, fun i _ => (hc.2 i).symm⟩
  · simpa [h.grLen] using h.gr.1
  · rw [← hc.2 i]
    simpa using h.gr.2 i (by rw [h.grLen]; exact hi)

private theorem restore {d' : Dec} {s' : MQ.State} (h : Layout start base len d st)
    (hr : Rel start d' s' full) (hp : Prefix base d.cx full gr) :
    Layout start base len d' { st with mq := s', gr := gr } := by
  have hs : d'.cx.size = d.cx.size := hr.cx.1.trans hp.size
  have keep {off : Nat} {c : Contexts} (hc : SliceRel d.cx (base + off) c) :
      SliceRel d'.cx (base + off) c := by
    refine ⟨by rw [hs]; exact hc.1, fun i hi => ?_⟩
    rw [hr.cx.2, hp.back _ (by omega)]
    exact hc.2 i hi
  refine ⟨⟨hr.sim, hr.aLo, hr.aHi⟩, hp.len, ?_, h.iaxLen, fun u => keep (h.iax u),
    h.iaidLen, keep h.iaid⟩
  change SliceRel d'.cx 0 gr
  refine ⟨by rw [hs, Nat.zero_add, hp.len]; exact hp.bound, fun i hi => ?_⟩
  rw [Nat.zero_add, hr.cx.2, hp.front i (by rw [← hp.len]; exact hi)]

/-- C8 on the refinement prefix of a shared arithmetic stream. The returned
layout includes all the original integer lists and the new GR_stats. -/
theorem refine_sim (p : JBIG2.Refine.Params) (hp : Refine.contextCount p.toSpec ≤ base)
    (h : Layout start base len d st) :
    ERel (fun x y => x.1.toSpec = y.1 ∧ Layout start base len x.2 y.2)
      ((JBIG2.Text.arithSource base len).refine p d)
      ((Text.arithSource len).refine p.toSpec st) := by
  have hr : Rel start d st.mq (cxOf d.cx) :=
    ⟨h.regs.sim, cxRel_cxOf d.cx, h.regs.aLo, h.regs.aHi⟩
  have hf := RefineEquiv.c8_refine_fast_rel p hr
  have hs := refine_prefix hp st.mq (initial_prefix h)
  simp only [JBIG2.Text.arithSource, Text.arithSource]
  generalize JBIG2.Refine.decode p d = X at hf ⊢
  generalize Refine.decode p.toSpec st.mq (cxOf d.cx) = Y at hf hs
  generalize Refine.decode p.toSpec st.mq st.gr = Z at hs ⊢
  cases hf with
  | none => cases hs; trivial
  | some hf =>
    cases hs with
    | some hs =>
      refine ⟨hf.1.trans hs.1, ?_⟩
      have hr' := hf.2
      rw [hs.2.1] at hr'
      exact restore h hr' hs.2.2

/-- The template alone determines the required capacity. Invalid AT pixels
lead to validation failure, so no refinement contexts are needed in that case. -/
theorem contextCount_le (p : JBIG2.Text.Params) (hr : p.refine = true)
    (sym : JBIG2.Bitmap) (dw dh dx dy : Int) :
    Refine.contextCount (JBIG2.Text.refineParams p sym dw dh dx dy).toSpec ≤
      JBIG2.Text.refineContextCount p := by
  simp only [Refine.contextCount, Refine.validate, JBIG2.Text.refineContextCount, hr,
    JBIG2.Refine.Params.toSpec, JBIG2.Refine.Params.specCore, JBIG2.Text.refineParams, ↓reduceIte]
  cases Refine.Template.ofGrTemplate p.rTemplate with
  | none => exact Nat.le_refl _
  | some t =>
    by_cases ha : Refine.regionATOk p.rAtPixels = true
    · simp only [ha, ↓reduceIte]
      cases t.offsets p.rAtPixels <;> simp
    · simp [ha]

/-- The arithmetic source simulation for arbitrary SBREFINE and SBRTEMPLATE. -/
theorem arith_sim (start : Nat) (p : JBIG2.Text.Params) (hlen : p.symCodeLen ≤ 63) :
    Refinement.SourceSim p
      (JBIG2.Text.arithSource (JBIG2.Text.refineContextCount p) p.symCodeLen)
      (Text.arithSource p.symCodeLen)
      (Layout start (JBIG2.Text.refineContextCount p) p.symCodeLen) where
  toSourceSim := integer_sim _ _ _ hlen
  refine hr sym dw dh dx dy _ _ h :=
    refine_sim _ (contextCount_le p hr sym dw dh dx dy) h

/-! ## Arithmetic decoder results -/

variable {p : JBIG2.Text.Params}

/-- C9 with refinement size limits. Either both procedures fail, or the decoded
bitmap, arithmetic state and all contexts agree. -/
theorem c9_text_checked (hlen : p.symCodeLen ≤ 63)
    (h : Layout start (JBIG2.Text.refineContextCount p) p.symCodeLen d st) :
    ERel (fun x y => x.1.toSpec = y.1 ∧
      Layout start (JBIG2.Text.refineContextCount p) p.symCodeLen x.2 y.2)
      (JBIG2.Text.decodeE p d)
      (Text.decode p.toSpec (Refinement.checked p (Text.arithSource p.symCodeLen)) st) :=
  Refinement.decodeWith_checked (arith_sim start p hlen) h

/-- C9 against the original unlimited arithmetic text specification, with final
registers and all context sets related after any sequence of refinements. -/
theorem c9_text_fast_rel (hlen : p.symCodeLen ≤ 63) (hl : p.refineLimits = none)
    (h : Layout start (JBIG2.Text.refineContextCount p) p.symCodeLen d st) :
    ERel (fun x y => x.1.toSpec = y.1 ∧
      Layout start (JBIG2.Text.refineContextCount p) p.symCodeLen x.2
        ⟨y.2.1, y.2.2.1, y.2.2.2⟩)
      (JBIG2.Text.decodeE p d) (Text.decodeArith p.toSpec st.mq st.ints st.gr) := by
  have he := Refinement.decodeWith_noLimits (arith_sim start p hlen) hl h
  change ERel _ (JBIG2.Text.decodeE p d) (Text.decode p.toSpec (Text.arithSource p.symCodeLen) st)
    at he
  unfold Text.decodeArith
  change ERel _ _ (Option.map _ (Text.decode p.toSpec (Text.arithSource p.symCodeLen) st))
  generalize JBIG2.Text.decodeE p d = x at he ⊢
  generalize Text.decode p.toSpec (Text.arithSource p.symCodeLen) st = y at he ⊢
  cases x <;> cases y <;> exact he

/-- Any successful fast run, even with finite limits, succeeds in the original
specification with the same bitmap and related final state. -/
theorem c9_text_fast_some (hlen : p.symCodeLen ≤ 63)
    (h : Layout start (JBIG2.Text.refineContextCount p) p.symCodeLen d st)
    {bm : JBIG2.Bitmap} {d' : Dec} (hok : JBIG2.Text.decodeE p d = .ok (bm, d')) :
    ∃ st' : ArithState, Text.decodeArith p.toSpec st.mq st.ints st.gr =
      some (bm.toSpec, st'.mq, st'.ints, st'.gr) ∧
      Layout start (JBIG2.Text.refineContextCount p) p.symCodeLen d' st' := by
  obtain ⟨st', he, h'⟩ := Refinement.decodeWith_ok (arith_sim start p hlen) h hok
  refine ⟨st', ?_, h'⟩
  unfold Text.decodeArith
  change Option.map _ (Text.decode p.toSpec (Text.arithSource p.symCodeLen) st) = _
  rw [he]; rfl

/-- The specification with fresh arithmetic contexts and guarded refinements.
The result retains the final state to support subsequent calls. -/
def checkedFresh (p : JBIG2.Text.Params) (data : List UInt8) : Option (Bitmap × ArithState) :=
  Text.decode p.toSpec (Refinement.checked p (Text.arithSource p.symCodeLen))
    ⟨MQ.initdec data, IntCxs.fresh p.symCodeLen, MQ.freshContexts (Text.refineContextCount p.toSpec)⟩

/-- Segment entry with the dispatch, region and code-length checks, followed
by the spec arithmetic procedure. A failed check is a failed decode. -/
def checkedRegion (L : Limits) (hdr : TextRegionHeader) (symbols : Array JBIG2.Bitmap)
    (len : Nat) (r : Reader) : Option (Bitmap × ArithState) :=
  if hdr.flags.huff then none else
  match JBIG2.Text.checkRegion L hdr symbols.size r.pos with
  | .error _ => none
  | .ok () =>
    match JBIG2.Text.checkCodeLen L len r.pos with
    | .error _ => none
    | .ok () => checkedFresh (JBIG2.Text.Params.ofHeader hdr symbols len (some L))
        (segment r.data r.pos r.stop)

/-- C9 at the arithmetic segment entry, including every rejected input. -/
theorem c9_decodeRegion_checked (L : Limits) (hdr : TextRegionHeader)
    (symbols : Array JBIG2.Bitmap) (len : Nat) (r : Reader) :
    ERel (fun x y => x.1.toSpec = y.1 ∧ Layout r.pos
      (JBIG2.Text.refineContextCount (JBIG2.Text.Params.ofHeader hdr symbols len (some L)))
      len x.2 y.2)
      (JBIG2.Text.decodeRegion L hdr symbols len r) (checkedRegion L hdr symbols len r) := by
  unfold JBIG2.Text.decodeRegion checkedRegion
  cases hdr.flags.huff with
  | true => trivial
  | false =>
    cases JBIG2.Text.checkRegion L hdr symbols.size r.pos with
    | error => trivial
    | ok u =>
      cases u
      cases hl : JBIG2.Text.checkCodeLen L len r.pos with
      | error => trivial
      | ok v =>
        cases v
        have hlen := ((JBIG2.Text.checkCodeLen_ok_iff L len r.pos).mp hl).1
        exact c9_text_checked (p := JBIG2.Text.Params.ofHeader hdr symbols len (some L)) hlen
          (layout_init r.data r.pos r.stop _ len)

/-- Soundness of the arithmetic segment decoder against the original `decodeArithFresh`,
including refined symbols under finite limits. -/
theorem c9_decodeRegion (L : Limits) (hdr : TextRegionHeader) (symbols : Array JBIG2.Bitmap)
    (len : Nat) (r : Reader) {bm : JBIG2.Bitmap} {d' : Dec}
    (hok : JBIG2.Text.decodeRegion L hdr symbols len r = .ok (bm, d')) :
    Text.decodeArithFresh (Text.Params.ofHeader hdr (symbols.toList.map JBIG2.Bitmap.toSpec) len)
      (segment r.data r.pos r.stop) = some bm.toSpec := by
  unfold JBIG2.Text.decodeRegion at hok
  cases hh : hdr.flags.huff <;> rw [hh] at hok
  · cases hc : JBIG2.Text.checkRegion L hdr symbols.size r.pos <;> rw [hc] at hok
    · cases hok
    · cases hl : JBIG2.Text.checkCodeLen L len r.pos <;> rw [hl] at hok
      · cases hok
      · have hlen := ((JBIG2.Text.checkCodeLen_ok_iff L len r.pos).mp hl).1
        let p := JBIG2.Text.Params.ofHeader hdr symbols len (some L)
        obtain ⟨st', he, _⟩ := c9_text_fast_some (p := p) hlen
          (layout_init r.data r.pos r.stop (JBIG2.Text.refineContextCount p) len) hok
        exact congrArg (Option.map (fun r => r.1)) he
  · cases hok

end JBIG2.Spec.TextEquiv.Arithmetic
