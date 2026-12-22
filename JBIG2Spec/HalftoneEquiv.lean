import JBIG2.PatternDict
import JBIG2.Halftone
import JBIG2Spec.SymbolDictEquiv
import JBIG2Spec.MmrEquiv

/-!
# C10: the fast pattern dictionary, grey-scale and halftone decoders equal their specifications

Plan.md §4 (C10), §5.2 "Halftones"; T.88 (08/2018 numbering, `docs/standard.md`) 6.7 (pattern
dictionaries, 6.7.5), Annex C (grey-scale images, C.5), 6.6 (halftone regions, 6.6.5), 7.4.4
and 7.4.5 (the segment data). The fast decoders `JBIG2.PatternDict` (`JBIG2/PatternDict.lean`),
`JBIG2.GrayScale` and `JBIG2.Halftone` (`JBIG2/Halftone.lean`) mirror the specifications
`JBIG2.Spec.PatternDict`, `JBIG2.Spec.GrayScale`, `JBIG2.Spec.Halftone` step for step (the
tables of their module docs); this module relates them one to one.

The coded data of a segment is, on the specification side, `MQEquiv.segment r.data r.pos r.stop`
(the bytes `[r.pos, r.stop)` of the reader); its bits are those of the fast MMR bit reader
(`remBits_segment`).

## Layers

1. **Pattern dictionary.** `collective_rel`: the collective bitmap by C6 (`c6_generic_fast_rel`
   from `init_sim`, fresh contexts) or C7 (`c7_mmr_fast_eq`); `cut_toSpec`: cutting by a
   REPLACE `combine` into a fresh bitmap (`Bitmap.get_combine`, C5's pixel lemma) is the spec's
   `cut`; `cutAll_toList`. Headline `c10_patternDict_fast_rel` (`TextEquiv.ERel`: both fail or
   both succeed with the patterns abstracting to the spec's), `c10_patternDict_fast_eq`;
   region level `c10_patternDict_decodeRegion_brel` (`SymbolDictEquiv.BRel`: the fast side
   may fail only when a limit of `decodeRegion` fails, `PatternLimitsOk`), soundness
   `c10_patternDict_decodeRegion`, completeness `c10_patternDict_decodeRegion_complete`.
2. **Grey-scale image.** `arithPlanes_rel` (C6 plane after plane: the C2 relation `Rel` of the
   final decoder of one plane is the start of the next, so the contexts carried across planes
   are related), `mmrPlanes_rel` (C7 plane after plane: the returned reader holds the bits the
   spec continues with), `codedPlanes_rel`; `xorPlane_toSpec` (byte XOR = per-pixel XOR for
   planes of one size), `ungray_toSpec`, `value_eq` (Horner over the planes most significant
   first = the spec's sum over the reversed list). Headline `c10_grayScale_fast_rel`: the spec's
   GSVALS are the fast `value planes x y` of the fast true planes.
3. **Halftone region.** `skipMask_toSpec`, `grayParams_toSpec`, `renderRow_rel`,
   `renderRows_rel` (C5 per placement); headline `c10_halftone_fast_rel`,
   `c10_halftone_fast_eq`; region level `c10_halftone_decodeRegion_brel` (the fast-only limit
   checks `HalftoneLimitsOk`: grid cells, patterns, grid and region sizes, work), soundness
   `c10_halftone_decodeRegion`, completeness `c10_halftone_decodeRegion_complete`.

The only hypothesis of the procedure-level headlines is, on the MMR path, that the bitmap
size passes `checkBitmapSize` (both fast MMR decoders check it; the specification has no
limit); `decodeRegion` checks exactly that size first, so the region-level theorems have no
hypothesis beyond the limits (and, for a halftone region, that the patterns have the size of
the dictionary header, which `patternDict_decodeRegion_dims` gives for a decoded dictionary).
-/

namespace JBIG2.Spec.HalftoneEquiv

open JBIG2.MQ (Dec)
open JBIG2.Spec.MQEquiv (Rel segment)
open JBIG2.Spec.TextEquiv (ERel)
open JBIG2.Spec.SymbolDictEquiv (BRel)

/-! ## `ERel` / `BRel` simp lemmas (private in their modules) -/

@[simp] private theorem eRel_ok_some {α β : Type} (R : α → β → Prop) (a : α) (b : β) :
    ERel R (.ok a) (some b) = R a b := rfl
@[simp] private theorem eRel_error_none {α β : Type} (R : α → β → Prop) (e : Error) :
    ERel R (.error e : Except Error α) (none : Option β) = True := rfl
@[simp] private theorem eRel_ok_none {α β : Type} (R : α → β → Prop) (a : α) :
    ERel R (.ok a) (none : Option β) = False := rfl
@[simp] private theorem eRel_error_some {α β : Type} (R : α → β → Prop) (e : Error) (b : β) :
    ERel R (.error e : Except Error α) (some b) = False := rfl

@[simp] private theorem bRel_ok_some {α β : Type} (bad : β → Prop) (R : α → β → Prop) (a : α)
    (b : β) : BRel bad R (.ok a) (some b) = R a b := rfl
@[simp] private theorem bRel_error_none {α β : Type} (bad : β → Prop) (R : α → β → Prop)
    (e : Error) : BRel bad R (.error e : Except Error α) (none : Option β) = True := rfl
@[simp] private theorem bRel_ok_none {α β : Type} (bad : β → Prop) (R : α → β → Prop) (a : α) :
    BRel bad R (.ok a) (none : Option β) = False := rfl
@[simp] private theorem bRel_error_some {α β : Type} (bad : β → Prop) (R : α → β → Prop)
    (e : Error) (b : β) : BRel bad R (.error e : Except Error α) (some b) = bad b := rfl

/-- `ERel` implies `BRel` for any `bad`. -/
theorem bRel_of_eRel {α β : Type} {bad : β → Prop} {R : α → β → Prop} :
    ∀ {x : Except Error α} {y : Option β}, ERel R x y → BRel bad R x y
  | .ok _, some _, h => h
  | .error _, none, _ => trivial
  | .ok _, none, h => h.elim
  | .error _, some _, h => h.elim

/-- A fast failure is `BRel`-related to anything when the `bad` condition holds. -/
theorem bRel_error {α β : Type} {P : Prop} {R : α → β → Prop} (hP : P) (e : Error) :
    ∀ y : Option β, BRel (fun _ => P) R (.error e : Except Error α) y
  | none => trivial
  | some _ => hP

/-! ## The coded bytes of a reader -/

/-- A reader holds exactly the bytes `segment r.data r.pos r.stop`. -/
theorem rd_segment (r : JBIG2.Reader) : Rd r (segment r.data r.pos r.stop) := by
  have hs := r.stop_le
  have hp := r.pos_le
  have e : r.data.size = r.data.data.size := rfl
  refine ⟨?_, ?_⟩
  · simp only [segment, List.length_take, List.length_drop, Array.length_toList]; omega
  · intro i hi
    have hl : r.pos + i < r.data.data.size := by
      simp only [segment, List.length_take, List.length_drop, Array.length_toList] at hi; omega
    simp only [segment, List.getElem_take, List.getElem_drop, Array.getElem_toList]
    rw [Array.getElem?_eq_getElem hl]

/-- The bits of a reader's coded bytes are the bits left in the MMR bit reader on it. -/
theorem remBits_segment (r : JBIG2.Reader) (s : Stage) :
    bitsOfList (segment r.data r.pos r.stop) = (BitReader.ofReader r s).remBits :=
  (BitReader.remBits_ofReader (rd_segment r) s).symm

/-- `checkBitmapSize` does not depend on the stage and offset it reports. -/
theorem checkBitmapSize_stage {L : Limits} {w h : Nat} {s : Stage} {o : Nat}
    (hc : checkBitmapSize L w h s o = .ok ()) (s' : Stage) (o' : Nat) :
    checkBitmapSize L w h s' o' = .ok () :=
  (checkBitmapSize_ok_iff L w h s' o').mpr ((checkBitmapSize_ok_iff L w h s o).mp hc)

/-- The spec MMR decoder returns a `w × h` bitmap. -/
theorem mmr_decode_dims {w h : Nat} {bits : List Bool} {b : Spec.Bitmap} {rest : List Bool}
    (hd : Spec.Mmr.decode w h bits = .ok (b, rest)) : b.width = w ∧ b.height = h := by
  unfold Spec.Mmr.decode at hd
  split at hd
  · cases hd
  · simp only [Except.ok.injEq, Prod.mk.injEq] at hd
    rw [← hd.1]
    exact ⟨rfl, rfl⟩

/-- An abstraction equation gives the fast size. -/
theorem dims_of_toSpec {b : JBIG2.Bitmap} {B : Spec.Bitmap} (h : b.toSpec = B) :
    b.width = B.width ∧ b.height = B.height := by
  subst h; exact ⟨rfl, rfl⟩

/-! ## 1. The pattern dictionary (6.7.5) -/

section PatternDict

open JBIG2.Spec.PatternDict (Params)

/-- Step 1: the fast collective bitmap and the specification's both fail or are equal through
`toSpec` (C7 on the MMR path, given the size check `Mmr.decode` makes; C6 otherwise). -/
theorem collective_rel (L : Limits) (p : Params) (r : JBIG2.Reader)
    (hL : p.mmr = true → checkBitmapSize L p.collectiveWidth p.height .mmr r.pos = .ok ()) :
    ERel (fun (b : JBIG2.Bitmap) B => b.toSpec = B) (JBIG2.PatternDict.collective L p r)
      (Spec.PatternDict.collective p (segment r.data r.pos r.stop)) := by
  unfold JBIG2.PatternDict.collective Spec.PatternDict.collective
  cases hm : p.mmr
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hrel : Rel r.pos (Dec.ofReader r (JBIG2.MQ.freshContexts
        (JBIG2.Generic.contextCount (JBIG2.PatternDict.genericParams p))))
        (Spec.MQ.initdec (segment r.data r.pos r.stop))
        (Spec.MQ.freshContexts (Spec.Generic.contextCount (Spec.PatternDict.genericParams p))) :=
      JBIG2.Spec.MQEquiv.init_sim r.data r.pos r.stop _ _
        (JBIG2.Spec.MQEquiv.freshContexts_rel _)
    have hR : Option.Rel (GenericEquiv.Out r.pos)
        (JBIG2.Generic.decode (JBIG2.PatternDict.genericParams p) (Dec.ofReader r
          (JBIG2.MQ.freshContexts (JBIG2.Generic.contextCount (JBIG2.PatternDict.genericParams p)))))
        (Spec.Generic.decode (Spec.PatternDict.genericParams p)
          (Spec.MQ.initdec (segment r.data r.pos r.stop))
          (Spec.MQ.freshContexts (Spec.Generic.contextCount (Spec.PatternDict.genericParams p)))) :=
      GenericEquiv.c6_generic_fast_rel _ hrel
    unfold Spec.Generic.decodeFresh
    revert hR
    generalize JBIG2.Generic.decode _ _ = A
    generalize Spec.Generic.decode _ _ _ = B
    intro hR
    cases hR with
    | none => simp
    | @some a b hab =>
      obtain ⟨bm, d⟩ := a
      simp only [Option.map_some, eRel_ok_some]
      exact hab.1
  · simp only [↓reduceIte]
    have h7 := MmrEquiv.c7_mmr_fast_eq L p.collectiveWidth p.height r (hL hm)
    rw [remBits_segment r .mmr]
    revert h7
    generalize JBIG2.Mmr.decode L _ _ r = A
    generalize Spec.Mmr.decode _ _ _ = B
    rcases A with e | ⟨b, r'⟩ <;> rcases B with e' | ⟨B, rest⟩ <;>
      simp only [MmrEquiv.ERel, eRel_error_none, eRel_ok_some, implies_true,
        false_implies]
    exact fun h => h.1

/-- Cutting by REPLACE `combine` into a fresh `HDPW × HDPH` bitmap is the spec's `cut`. -/
theorem cut_toSpec (p : Params) (coll : JBIG2.Bitmap) (g : Nat) :
    (JBIG2.PatternDict.cut p coll g).toSpec = Spec.PatternDict.cut p coll.toSpec g := by
  refine Spec.Bitmap.ext (JBIG2.Bitmap.toSpec_wf _) (Spec.Bitmap.wf_ofFn _ _ _) ?_ ?_ ?_
  · simp only [JBIG2.Bitmap.toSpec_width, JBIG2.PatternDict.cut, JBIG2.Bitmap.width_combine,
      JBIG2.Bitmap.width_alloc]; rfl
  · simp only [JBIG2.Bitmap.toSpec_height, JBIG2.PatternDict.cut, JBIG2.Bitmap.height_combine,
      JBIG2.Bitmap.height_alloc]; rfl
  intro x y hx hy
  have hx' : x < p.width := by
    simpa only [JBIG2.Bitmap.toSpec_width, JBIG2.PatternDict.cut, JBIG2.Bitmap.width_combine,
      JBIG2.Bitmap.width_alloc] using hx
  have hy' : y < p.height := by
    simpa only [JBIG2.Bitmap.toSpec_height, JBIG2.PatternDict.cut, JBIG2.Bitmap.height_combine,
      JBIG2.Bitmap.height_alloc] using hy
  rw [JBIG2.Bitmap.toSpec_get, Spec.PatternDict.get_cut p _ g x y hx' hy',
    JBIG2.Bitmap.toSpec_get, JBIG2.PatternDict.cut, JBIG2.Bitmap.get_combine,
    JBIG2.Bitmap.get_alloc]
  have e1 : (JBIG2.Bitmap.alloc p.width p.height false).width = p.width := rfl
  have e2 : (JBIG2.Bitmap.alloc p.width p.height false).height = p.height := rfl
  by_cases hc : p.width * g + x < coll.width ∧ y < coll.height
  · rw [ite_eq_left (by omega), CombOp.apply_replace]
    congr 1 <;> omega
  · rw [ite_eq_right (by omega), JBIG2.Bitmap.get_eq_false hc]
    simp

/-- `cutAll` appends the patterns `g … g + n − 1`. -/
theorem cutAll_toList (p : Params) (coll : JBIG2.Bitmap) :
    ∀ (n g : Nat) (acc : Array JBIG2.Bitmap), (JBIG2.PatternDict.cutAll p coll n g acc).toList =
      acc.toList ++ (List.range' g n).map (JBIG2.PatternDict.cut p coll)
  | 0, g, acc => by simp [JBIG2.PatternDict.cutAll]
  | n + 1, g, acc => by
    rw [JBIG2.PatternDict.cutAll, cutAll_toList p coll n (g + 1), List.range'_succ]
    simp

/-- **C10, pattern dictionary (procedure level).** The fast decoder and the specification on
the reader's coded bytes both fail or both succeed, the fast patterns abstracting to the
spec's one by one. Hypothesis: on the MMR path the collective bitmap passes the size check
of `Mmr.decode` (`decodeRegion` checks it first). -/
theorem c10_patternDict_fast_rel (L : Limits) (p : Params) (r : JBIG2.Reader)
    (hL : p.mmr = true → checkBitmapSize L p.collectiveWidth p.height .mmr r.pos = .ok ()) :
    ERel (fun (pats : Array JBIG2.Bitmap) sp => pats.toList.map JBIG2.Bitmap.toSpec = sp)
      (JBIG2.PatternDict.decode L p r) (Spec.PatternDict.decode p (segment r.data r.pos r.stop)) := by
  have hc := collective_rel L p r hL
  unfold JBIG2.PatternDict.decode Spec.PatternDict.decode
  revert hc
  generalize JBIG2.PatternDict.collective L p r = A
  generalize Spec.PatternDict.collective p _ = B
  rcases A with e | coll <;> rcases B with _ | C <;>
    simp only [eRel_error_none, eRel_ok_some, eRel_ok_none, eRel_error_some, Option.map_none,
      Option.map_some, imp_self]
  intro hC
  subst hC
  rw [cutAll_toList]
  simp [List.range_eq_range', cut_toSpec]

/-- C10, pattern dictionary, as an equation of `Option`s. -/
theorem c10_patternDict_fast_eq (L : Limits) (p : Params) (r : JBIG2.Reader)
    (hL : p.mmr = true → checkBitmapSize L p.collectiveWidth p.height .mmr r.pos = .ok ()) :
    (match JBIG2.PatternDict.decode L p r with
      | .ok pats => some (pats.toList.map JBIG2.Bitmap.toSpec)
      | .error _ => none) = Spec.PatternDict.decode p (segment r.data r.pos r.stop) := by
  have h := c10_patternDict_fast_rel L p r hL
  revert h
  generalize JBIG2.PatternDict.decode L p r = A
  generalize Spec.PatternDict.decode p _ = B
  rcases A with e | pats <;> rcases B with _ | sp <;> simp

/-- The limits `JBIG2.PatternDict.decodeRegion` checks (the specification has none):
HNUMPATS ≤ `maxPatterns` and the collective bitmap's size. -/
def PatternLimitsOk (L : Limits) (hdr : PatternDictHeader) (o : Nat) : Prop :=
  L.check .patterns (Params.ofHeader hdr).count .patternDict o = .ok () ∧
    checkBitmapSize L (Params.ofHeader hdr).collectiveWidth (Params.ofHeader hdr).height
      .patternDict o = .ok ()

/-- **C10, pattern dictionary (segment level).** `decodeRegion` and the specification on the
segment's coded bytes are `BRel`-related: both succeed with equal patterns (through `toSpec`),
or both fail, or the fast decoder failed on a limit (`PatternLimitsOk` false). -/
theorem c10_patternDict_decodeRegion_brel (L : Limits) (hdr : PatternDictHeader)
    (r : JBIG2.Reader) :
    BRel (fun _ => ¬ PatternLimitsOk L hdr r.pos)
      (fun (pats : Array JBIG2.Bitmap) sp => pats.toList.map JBIG2.Bitmap.toSpec = sp)
      (JBIG2.PatternDict.decodeRegion L hdr r)
      (Spec.PatternDict.decode (Params.ofHeader hdr) (segment r.data r.pos r.stop)) := by
  unfold JBIG2.PatternDict.decodeRegion
  simp only [bind, Except.bind]
  cases h1 : L.check .patterns (Params.ofHeader hdr).count .patternDict r.pos with
  | error e => exact bRel_error (fun h => by rw [h.1] at h1; cases h1) e _
  | ok u =>
    simp only
    cases h2 : checkBitmapSize L (Params.ofHeader hdr).collectiveWidth (Params.ofHeader hdr).height
        .patternDict r.pos with
    | error e => exact bRel_error (fun h => by rw [h.2] at h2; cases h2) e _
    | ok v =>
      simp only
      exact bRel_of_eRel (c10_patternDict_fast_rel L _ r
        (fun _ => checkBitmapSize_stage h2 .mmr r.pos))

/-- C10 soundness at the segment level: a successful `decodeRegion` returns the patterns the
specification decodes from the segment's coded bytes. -/
theorem c10_patternDict_decodeRegion (L : Limits) (hdr : PatternDictHeader) (r : JBIG2.Reader)
    {pats : Array JBIG2.Bitmap} (h : JBIG2.PatternDict.decodeRegion L hdr r = .ok pats) :
    Spec.PatternDict.decode (Params.ofHeader hdr) (segment r.data r.pos r.stop) =
      some (pats.toList.map JBIG2.Bitmap.toSpec) := by
  have hb := c10_patternDict_decodeRegion_brel L hdr r
  rw [h] at hb
  revert hb
  generalize Spec.PatternDict.decode _ _ = B
  rcases B with _ | sp <;> simp only [bRel_ok_none, bRel_ok_some, false_implies]
  intro e; rw [e]

/-- C10 completeness at the segment level (rule 5): within the limits, `decodeRegion`
succeeds whenever the specification decodes the segment's coded bytes, with its patterns. -/
theorem c10_patternDict_decodeRegion_complete (L : Limits) (hdr : PatternDictHeader)
    (r : JBIG2.Reader) (hok : PatternLimitsOk L hdr r.pos) {sp : List Spec.Bitmap}
    (hs : Spec.PatternDict.decode (Params.ofHeader hdr) (segment r.data r.pos r.stop) = some sp) :
    ∃ pats, JBIG2.PatternDict.decodeRegion L hdr r = .ok pats ∧
      pats.toList.map JBIG2.Bitmap.toSpec = sp := by
  have hb := c10_patternDict_decodeRegion_brel L hdr r
  rw [hs] at hb
  revert hb
  generalize JBIG2.PatternDict.decodeRegion L hdr r = A
  rcases A with e | pats <;> simp only [bRel_error_some, bRel_ok_some]
  · intro h; exact (h hok).elim
  · intro h; exact ⟨pats, rfl, h⟩

/-- The patterns of a decoded dictionary are `HDPW × HDPH` (through the specification's
`decode_dims`): the hypothesis of the halftone region theorems. -/
theorem patternDict_decodeRegion_dims (L : Limits) (hdr : PatternDictHeader) (r : JBIG2.Reader)
    {pats : Array JBIG2.Bitmap} (h : JBIG2.PatternDict.decodeRegion L hdr r = .ok pats) :
    ∀ pat ∈ pats, pat.width = hdr.width ∧ pat.height = hdr.height := by
  have hs := c10_patternDict_decodeRegion L hdr r h
  intro pat hp
  have hm : pat.toSpec ∈ pats.toList.map JBIG2.Bitmap.toSpec :=
    List.mem_map_of_mem (Array.mem_toList_iff.mpr hp)
  obtain ⟨h1, h2, -⟩ := Spec.PatternDict.decode_dims hs _ hm
  exact ⟨h1, h2⟩

end PatternDict

/-! ## 2. The grey-scale image (Annex C) -/

section GrayScale

/-- Every bitmap of `cs` is `w × h`. -/
def Dims (w h : Nat) (cs : List JBIG2.Bitmap) : Prop := ∀ c ∈ cs, c.width = w ∧ c.height = h

/-- Arithmetic planes (C6 plane after plane): from MQ decoders related as in C2, the fast
`arithPlanes` and the specification's both fail or both succeed with the planes abstracting
to the spec's (each `GBW × GBH`) and the final decoders related — the decoder registers and
the contexts carried from one plane to the next stay related. -/
theorem arithPlanes_rel (gp : JBIG2.Generic.Params) (o start : Nat) :
    ∀ (n : Nat) (d : Dec) (s : Spec.MQ.State) (cxs : Spec.MQ.Contexts), Rel start d s cxs →
      ERel (fun (x : List JBIG2.Bitmap × Dec)
          (y : List Spec.Bitmap × Spec.MQ.State × Spec.MQ.Contexts) =>
          x.1.map JBIG2.Bitmap.toSpec = y.1 ∧ Dims gp.width gp.height x.1 ∧
            Rel start x.2 y.2.1 y.2.2)
        (JBIG2.GrayScale.arithPlanes gp o n d) (Spec.GrayScale.arithPlanes gp.toSpec n s cxs)
  | 0, d, s, cxs, h => by
    simp only [JBIG2.GrayScale.arithPlanes, Spec.GrayScale.arithPlanes, eRel_ok_some, List.map_nil]
    exact ⟨by simp, by simp [Dims], h⟩
  | n + 1, d, s, cxs, h => by
    have h6 := GenericEquiv.c6_generic_fast_rel gp h
    unfold JBIG2.GrayScale.arithPlanes Spec.GrayScale.arithPlanes
    generalize hB : Spec.Generic.decode gp.toSpec s cxs = B at h6 ⊢
    generalize JBIG2.Generic.decode gp d = A at h6 ⊢
    cases h6 with
    | none => simp
    | @some a b hab =>
      obtain ⟨bm, d'⟩ := a
      obtain ⟨B', s', c'⟩ := b
      obtain ⟨h1, h2⟩ := hab
      have hd := Spec.Generic.decode_dims hB
      have ih := arithPlanes_rel gp o start n d' s' c' h2
      simp only
      revert ih
      generalize JBIG2.GrayScale.arithPlanes gp o n d' = X
      generalize Spec.GrayScale.arithPlanes gp.toSpec n s' c' = Y
      rcases X with e | ⟨bs, d2⟩ <;> rcases Y with _ | ⟨Bs, s2, c2⟩ <;>
        simp only [eRel_error_none, eRel_ok_some, eRel_ok_none, eRel_error_some, imp_self]
      rintro ⟨g1, g2, g3⟩
      refine ⟨by simp [g1, h1], ?_, g3⟩
      intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hc
      · have := dims_of_toSpec h1
        exact ⟨this.1.trans hd.1, this.2.trans hd.2⟩
      · exact g2 c hc

/-- MMR planes (C7 plane after plane): the fast `mmrPlanes` and the specification's on the
bits left in the reader both fail or both succeed with the planes abstracting to the spec's
(each `w × h`) and the returned reader holding exactly the bits the spec returns. -/
theorem mmrPlanes_rel (L : Limits) (w h : Nat) (hL : ∀ o, checkBitmapSize L w h .mmr o = .ok ()) :
    ∀ (n : Nat) (r : JBIG2.Reader),
      ERel (fun (x : List JBIG2.Bitmap × JBIG2.Reader) (y : List Spec.Bitmap × List Bool) =>
          x.1.map JBIG2.Bitmap.toSpec = y.1 ∧ Dims w h x.1 ∧
            (BitReader.ofReader x.2 .mmr).remBits = y.2)
        (JBIG2.GrayScale.mmrPlanes L w h n r)
        (Spec.GrayScale.mmrPlanes w h n (BitReader.ofReader r .mmr).remBits)
  | 0, r => by simp [JBIG2.GrayScale.mmrPlanes, Spec.GrayScale.mmrPlanes, Dims]
  | n + 1, r => by
    have h7 := MmrEquiv.c7_mmr_fast_eq_terminated L w h r (hL r.pos)
    unfold JBIG2.GrayScale.mmrPlanes Spec.GrayScale.mmrPlanes
    generalize hB : Spec.Mmr.decodeTerminated w h _ = B at h7 ⊢
    generalize JBIG2.Mmr.decodeTerminated L w h r = A at h7 ⊢
    rcases A with e | ⟨bm, r'⟩ <;> rcases B with e' | ⟨B', rest⟩ <;>
      simp only [MmrEquiv.ERel] at h7
    · simp
    · obtain ⟨g1, g2, -, -⟩ := h7
      have hd := mmr_decode_dims (Spec.Mmr.decodeTerminated_decode hB)
      have ih := mmrPlanes_rel L w h hL n r'
      rw [g2] at ih
      simp only
      revert ih
      generalize JBIG2.GrayScale.mmrPlanes L w h n r' = X
      generalize Spec.GrayScale.mmrPlanes w h n rest = Y
      rcases X with e | ⟨bs, r2⟩ <;> rcases Y with _ | ⟨Bs, rest2⟩ <;>
        simp only [eRel_error_none, eRel_ok_some, eRel_ok_none, eRel_error_some, imp_self]
      rintro ⟨k1, k2, k3⟩
      refine ⟨by simp [k1, g1], ?_, k3⟩
      intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hc
      · have := dims_of_toSpec g1
        exact ⟨this.1.trans hd.1, this.2.trans hd.2⟩
      · exact k2 c hc

/-- The coded planes: the fast `codedPlanes` and the specification's on the reader's coded
bytes both fail or both succeed with the planes abstracting to the spec's, each `GSW × GSH`. -/
theorem codedPlanes_rel (L : Limits) (p : JBIG2.GrayScale.Params) (r : JBIG2.Reader)
    (hL : p.mmr = true → ∀ o, checkBitmapSize L p.width p.height .mmr o = .ok ()) :
    ERel (fun (cs : List JBIG2.Bitmap) scs =>
        cs.map JBIG2.Bitmap.toSpec = scs ∧ Dims p.width p.height cs)
      (JBIG2.GrayScale.codedPlanes L p r)
      (Spec.GrayScale.codedPlanes p.toSpec (segment r.data r.pos r.stop)) := by
  unfold JBIG2.GrayScale.codedPlanes Spec.GrayScale.codedPlanes
  cases hm : p.mmr
  · have hm' : p.toSpec.mmr = false := hm
    simp only [hm', Bool.false_eq_true, ↓reduceIte]
    have hrel : Rel r.pos (Dec.ofReader r (JBIG2.MQ.freshContexts
        (JBIG2.Generic.contextCount (JBIG2.GrayScale.genericParams p))))
        (Spec.MQ.initdec (segment r.data r.pos r.stop))
        (Spec.MQ.freshContexts (Spec.Generic.contextCount
          (Spec.GrayScale.genericParams p.toSpec))) :=
      JBIG2.Spec.MQEquiv.init_sim r.data r.pos r.stop _ _
        (JBIG2.Spec.MQEquiv.freshContexts_rel _)
    have hR : ERel (fun (x : List JBIG2.Bitmap × Dec)
          (y : List Spec.Bitmap × Spec.MQ.State × Spec.MQ.Contexts) =>
          x.1.map JBIG2.Bitmap.toSpec = y.1 ∧ Dims p.width p.height x.1 ∧
            Rel r.pos x.2 y.2.1 y.2.2)
        (JBIG2.GrayScale.arithPlanes (JBIG2.GrayScale.genericParams p) r.pos p.bpp
          (Dec.ofReader r (JBIG2.MQ.freshContexts
            (JBIG2.Generic.contextCount (JBIG2.GrayScale.genericParams p)))))
        (Spec.GrayScale.arithPlanes (Spec.GrayScale.genericParams p.toSpec) p.toSpec.bpp
          (Spec.MQ.initdec (segment r.data r.pos r.stop))
          (Spec.MQ.freshContexts (Spec.Generic.contextCount
            (Spec.GrayScale.genericParams p.toSpec)))) :=
      arithPlanes_rel _ r.pos r.pos p.bpp _ _ _ hrel
    revert hR
    generalize JBIG2.GrayScale.arithPlanes _ _ _ _ = A
    generalize Spec.GrayScale.arithPlanes _ _ _ _ = B
    rcases A with e | ⟨cs, d⟩ <;> rcases B with _ | ⟨scs, s, c⟩ <;>
      simp only [eRel_error_none, eRel_ok_some, eRel_ok_none, eRel_error_some, Option.map_none,
        Option.map_some, imp_self]
    rintro ⟨g1, g2, -⟩
    exact ⟨g1, g2⟩
  · have hm' : p.toSpec.mmr = true := hm
    simp only [hm', ↓reduceIte]
    rw [remBits_segment r .mmr]
    have hR : ERel (fun (x : List JBIG2.Bitmap × JBIG2.Reader) (y : List Spec.Bitmap × List Bool) =>
          x.1.map JBIG2.Bitmap.toSpec = y.1 ∧ Dims p.width p.height x.1 ∧
            (BitReader.ofReader x.2 .mmr).remBits = y.2)
        (JBIG2.GrayScale.mmrPlanes L p.width p.height p.bpp r)
        (Spec.GrayScale.mmrPlanes p.toSpec.width p.toSpec.height p.toSpec.bpp
          (BitReader.ofReader r .mmr).remBits) :=
      mmrPlanes_rel L p.width p.height (hL hm) p.bpp r
    revert hR
    generalize JBIG2.GrayScale.mmrPlanes _ _ _ _ _ = A
    generalize Spec.GrayScale.mmrPlanes _ _ _ _ = B
    rcases A with e | ⟨cs, r'⟩ <;> rcases B with _ | ⟨scs, rest⟩ <;>
      simp only [eRel_error_none, eRel_ok_some, eRel_ok_none, eRel_error_some, Option.map_none,
        Option.map_some, imp_self]
    rintro ⟨g1, g2, -⟩
    exact ⟨g1, g2⟩

/-- `xorPlane.row` keeps the size. -/
theorem xorPlane_row_dims (hi : JBIG2.Bitmap) (y : Nat) : ∀ (n c : Nat) (b : JBIG2.Bitmap),
    (JBIG2.GrayScale.xorPlane.row hi y c n b).width = b.width ∧
      (JBIG2.GrayScale.xorPlane.row hi y c n b).height = b.height
  | 0, _, _ => ⟨rfl, rfl⟩
  | n + 1, c, b => by
    rw [JBIG2.GrayScale.xorPlane.row]
    obtain ⟨h1, h2⟩ := xorPlane_row_dims hi y n (c + 1) _
    rw [h1, h2]
    simp

/-- The pixels of `xorPlane.row`: in row `y`, the bytes `c … c + n − 1` are XORed with `hi`'s
(of the same width). -/
theorem xorPlane_row_get (hi : JBIG2.Bitmap) (y : Nat) : ∀ (n c : Nat) (b : JBIG2.Bitmap),
    hi.width = b.width → ∀ x y',
      (JBIG2.GrayScale.xorPlane.row hi y c n b).get x y' =
        if y' = y ∧ c ≤ x / 8 ∧ x / 8 < c + n ∧ x < b.width ∧ y < b.height then
          (b.get x y' ^^ hi.get x y')
        else b.get x y'
  | 0, c, b, _, x, y' => by
    rw [ite_eq_right (by omega)]; rfl
  | n + 1, c, b, hw, x, y' => by
    rw [JBIG2.GrayScale.xorPlane.row, xorPlane_row_get hi y n (c + 1) _ (by simp [hw])]
    simp only [JBIG2.Bitmap.width_setByte, JBIG2.Bitmap.height_setByte]
    rw [JBIG2.Bitmap.get_setByte]
    have hk : x % 8 < 8 := Nat.mod_lt _ (by decide)
    have hx8 : 8 * (x / 8) + x % 8 = x := by omega
    by_cases h1 : y' = y ∧ x / 8 = c ∧ x < b.width ∧ y < b.height
    · obtain ⟨rfl, rfl, hx, hy⟩ := h1
      have hc : ¬ (y' = y' ∧ x / 8 + 1 ≤ x / 8 ∧ x / 8 < x / 8 + 1 + n ∧ x < b.width ∧
          y' < b.height) := by omega
      have hc' : y' = y' ∧ x / 8 ≤ x / 8 ∧ x / 8 < x / 8 + (n + 1) ∧ x < b.width ∧
          y' < b.height := by omega
      rw [ite_eq_right hc, ite_eq_left ⟨rfl, rfl, hx, hy⟩, ite_eq_left hc',
        JBIG2.Bitmap.bitAt_xor _ _ hk, JBIG2.Bitmap.bitAt_rowByte _ _ _ hk (by omega),
        JBIG2.Bitmap.bitAt_rowByte _ _ _ hk (by omega), hx8]
    · rw [ite_eq_right h1]
      by_cases h2 : y' = y ∧ c + 1 ≤ x / 8 ∧ x / 8 < c + 1 + n ∧ x < b.width ∧ y < b.height
      · have h2' : y' = y ∧ c ≤ x / 8 ∧ x / 8 < c + (n + 1) ∧ x < b.width ∧ y < b.height := by
          omega
        rw [ite_eq_left h2, ite_eq_left h2']
      · have h2' : ¬ (y' = y ∧ c ≤ x / 8 ∧ x / 8 < c + (n + 1) ∧ x < b.width ∧
            y < b.height) := by omega
        rw [ite_eq_right h2, ite_eq_right h2']

/-- `xorPlane.rows` keeps the size. -/
theorem xorPlane_rows_dims (hi : JBIG2.Bitmap) (s : Nat) : ∀ (n y : Nat) (b : JBIG2.Bitmap),
    (JBIG2.GrayScale.xorPlane.rows hi s y n b).width = b.width ∧
      (JBIG2.GrayScale.xorPlane.rows hi s y n b).height = b.height
  | 0, _, _ => ⟨rfl, rfl⟩
  | n + 1, y, b => by
    rw [JBIG2.GrayScale.xorPlane.rows]
    obtain ⟨h1, h2⟩ := xorPlane_rows_dims hi s n (y + 1) _
    obtain ⟨k1, k2⟩ := xorPlane_row_dims hi y s 0 b
    exact ⟨h1.trans k1, h2.trans k2⟩

/-- The pixels of `xorPlane.rows`: rows `y … y + n − 1` XORed with `hi` (same width, `s`
bytes covering a row). -/
theorem xorPlane_rows_get (hi : JBIG2.Bitmap) (s : Nat) (hs : ∀ x, x < hi.width → x / 8 < s) :
    ∀ (n y : Nat) (b : JBIG2.Bitmap), hi.width = b.width → ∀ x y',
      (JBIG2.GrayScale.xorPlane.rows hi s y n b).get x y' =
        if y ≤ y' ∧ y' < y + n ∧ x < b.width ∧ y' < b.height then (b.get x y' ^^ hi.get x y')
        else b.get x y'
  | 0, y, b, _, x, y' => by
    rw [ite_eq_right (by omega)]; rfl
  | n + 1, y, b, hw, x, y' => by
    obtain ⟨k1, k2⟩ := xorPlane_row_dims hi y s 0 b
    rw [JBIG2.GrayScale.xorPlane.rows, xorPlane_rows_get hi s hs n (y + 1) _ (by rw [k1, hw]),
      k1, k2, xorPlane_row_get hi y s 0 b hw x y']
    by_cases h1 : y' = y ∧ 0 ≤ x / 8 ∧ x / 8 < 0 + s ∧ x < b.width ∧ y < b.height
    · obtain ⟨rfl, -, -, hx, hy⟩ := h1
      have hc : ¬ (y' + 1 ≤ y' ∧ y' < y' + 1 + n ∧ x < b.width ∧ y' < b.height) := by omega
      have hc' : y' ≤ y' ∧ y' < y' + (n + 1) ∧ x < b.width ∧ y' < b.height := by omega
      rw [ite_eq_right hc, ite_eq_left hc']
      have : y' = y' ∧ 0 ≤ x / 8 ∧ x / 8 < 0 + s ∧ x < b.width ∧ y' < b.height :=
        ⟨rfl, Nat.zero_le _, by have := hs x (by omega); omega, hx, hy⟩
      rw [ite_eq_left this]
    · rw [ite_eq_right h1]
      by_cases h2 : y' = y ∧ x < b.width ∧ y' < b.height
      · obtain ⟨rfl, hx, hy⟩ := h2
        exact absurd ⟨rfl, Nat.zero_le _, by have := hs x (by omega); omega, hx, hy⟩ h1
      · by_cases h3 : y + 1 ≤ y' ∧ y' < y + 1 + n ∧ x < b.width ∧ y' < b.height
        · rw [ite_eq_left h3, ite_eq_left (by omega)]
        · rw [ite_eq_right h3, ite_eq_right (by omega)]

/-- `xorPlane` has the size of `lo`. -/
theorem xorPlane_dims (hi lo : JBIG2.Bitmap) :
    (JBIG2.GrayScale.xorPlane hi lo).width = lo.width ∧
      (JBIG2.GrayScale.xorPlane hi lo).height = lo.height := by
  rw [JBIG2.GrayScale.xorPlane_eq]
  exact xorPlane_rows_dims hi lo.stride lo.height 0 lo

/-- **Byte XOR = per-pixel XOR**: for planes of one width, the fast `xorPlane` abstracts to
the specification's (C.5 step 3 b). -/
theorem xorPlane_toSpec (hi lo : JBIG2.Bitmap) (hw : hi.width = lo.width) :
    (JBIG2.GrayScale.xorPlane hi lo).toSpec =
      Spec.GrayScale.xorPlane lo.width lo.height hi.toSpec lo.toSpec := by
  obtain ⟨d1, d2⟩ := xorPlane_dims hi lo
  refine Spec.Bitmap.ext (JBIG2.Bitmap.toSpec_wf _) (Spec.Bitmap.wf_ofFn _ _ _) d1 d2 ?_
  intro x y hx hy
  simp only [JBIG2.Bitmap.toSpec_width, JBIG2.Bitmap.toSpec_height, d1, d2] at hx hy
  have hs : ∀ x, x < hi.width → x / 8 < lo.stride := by
    intro x hx'
    simp only [JBIG2.Bitmap.stride, JBIG2.Bitmap.strideOf]; omega
  rw [JBIG2.Bitmap.toSpec_get, Spec.GrayScale.xorPlane, Spec.Bitmap.get_ofFn,
    JBIG2.GrayScale.xorPlane_eq, xorPlane_rows_get hi lo.stride hs lo.height 0 lo hw,
    JBIG2.Bitmap.toSpec_get, JBIG2.Bitmap.toSpec_get, ite_eq_left (by omega),
    decide_eq_true ⟨hx, hy⟩, Bool.true_and, Bool.xor_comm]

/-- Gray decoding commutes with the abstraction (planes of one size `w × h`). -/
theorem ungray_toSpec (w h : Nat) : ∀ (hi : Option JBIG2.Bitmap) (cs : List JBIG2.Bitmap),
    (∀ b ∈ hi, b.width = w ∧ b.height = h) → Dims w h cs →
      (JBIG2.GrayScale.ungray hi cs).map JBIG2.Bitmap.toSpec =
        Spec.GrayScale.ungray w h (hi.map JBIG2.Bitmap.toSpec) (cs.map JBIG2.Bitmap.toSpec)
  | _, [], _, _ => by simp [JBIG2.GrayScale.ungray, Spec.GrayScale.ungray]
  | none, c :: cs, _, hd => by
    have hc := hd c (List.mem_cons_self ..)
    have ih := ungray_toSpec w h (some c) cs (by simp [hc]) (fun b hb => hd b (by simp [hb]))
    simp only [JBIG2.GrayScale.ungray, List.map_cons, Option.map_none, Spec.GrayScale.ungray,
      ih, Option.map_some]
  | some hi, c :: cs, hh, hd => by
    have hc := hd c (List.mem_cons_self ..)
    have hhi := hh hi rfl
    obtain ⟨t1, t2⟩ := xorPlane_dims hi c
    have ih := ungray_toSpec w h (some (JBIG2.GrayScale.xorPlane hi c)) cs
      (by simp [t1, t2, hc]) (fun b hb => hd b (by simp [hb]))
    simp only [JBIG2.GrayScale.ungray, List.map_cons, Option.map_some, Spec.GrayScale.ungray,
      ih, xorPlane_toSpec hi c (hhi.1.trans hc.1.symm), hc.1, hc.2]

/-- The spec value of a plane list with one more (most significant) plane. -/
theorem value_append (x y : Nat) : ∀ (l : List Spec.Bitmap) (q : Spec.Bitmap),
    Spec.GrayScale.value (l ++ [q]) x y =
      Spec.GrayScale.value l x y + 2 ^ l.length * (q.get x y).toNat
  | [], q => by simp [Spec.GrayScale.value]
  | pl :: l, q => by
    simp only [List.cons_append, Spec.GrayScale.value, value_append x y l q, List.length_cons,
      Nat.pow_succ]
    generalize 2 ^ l.length = P
    generalize (q.get x y).toNat = b
    rw [Nat.mul_add, Nat.mul_comm P 2, Nat.mul_assoc]
    omega

/-- Horner from an accumulator `a`. -/
theorem foldl_value (x y : Nat) : ∀ (planes : List JBIG2.Bitmap) (a : Nat),
    planes.foldl (fun acc pl => 2 * acc + (pl.get x y).toNat) a =
      a * 2 ^ planes.length +
        Spec.GrayScale.value (planes.map JBIG2.Bitmap.toSpec).reverse x y
  | [], a => by simp [Spec.GrayScale.value]
  | pl :: rest, a => by
    rw [List.foldl_cons, foldl_value x y rest, List.map_cons, List.reverse_cons, value_append,
      JBIG2.Bitmap.toSpec_get, List.length_reverse, List.length_map, List.length_cons,
      Nat.pow_succ]
    generalize 2 ^ rest.length = P
    generalize (pl.get x y).toNat = b
    generalize Spec.GrayScale.value _ x y = V
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm b P, Nat.mul_comm P 2, Nat.mul_left_comm a 2 P]
    omega

/-- **Horner = sum**: the fast `value` over the true planes most significant first is the
specification's `value` over the reversed (least significant first) abstracted planes. -/
theorem value_eq (planes : List JBIG2.Bitmap) (x y : Nat) :
    JBIG2.GrayScale.value planes x y =
      Spec.GrayScale.value (planes.map JBIG2.Bitmap.toSpec).reverse x y := by
  unfold JBIG2.GrayScale.value
  rw [foldl_value]
  simp

/-- **C10, grey-scale image (procedure level).** The fast decoder and the specification on the
reader's coded bytes both fail or both succeed, the specification's GSVALS being, row by row,
the fast `value planes x y` of the fast true planes. Hypothesis: on the MMR path the planes
pass the size check of `Mmr.decodeTerminated` (`Halftone.decodeRegion` checks the grid first). -/
theorem c10_grayScale_fast_rel (L : Limits) (p : JBIG2.GrayScale.Params) (r : JBIG2.Reader)
    (hL : p.mmr = true → checkBitmapSize L p.width p.height .mmr r.pos = .ok ()) :
    ERel (fun (planes : List JBIG2.Bitmap) gi =>
        gi = (List.range p.height).map fun y => (List.range p.width).map fun x =>
          JBIG2.GrayScale.value planes x y)
      (JBIG2.GrayScale.decode L p r)
      (Spec.GrayScale.decode p.toSpec (segment r.data r.pos r.stop)) := by
  have hc := codedPlanes_rel L p r (fun hm o => checkBitmapSize_stage (hL hm) .mmr o)
  unfold JBIG2.GrayScale.decode Spec.GrayScale.decode
  revert hc
  generalize JBIG2.GrayScale.codedPlanes L p r = A
  generalize Spec.GrayScale.codedPlanes _ _ = B
  rcases A with e | cs <;> rcases B with _ | scs <;>
    simp only [eRel_error_none, eRel_ok_some, eRel_ok_none, eRel_error_some, Option.map_none,
      Option.map_some, imp_self]
  rintro ⟨g1, g2⟩
  subst g1
  have hu := ungray_toSpec p.width p.height none cs (by simp) g2
  simp only [Option.map_none] at hu
  have e1 : p.toSpec.width = p.width := rfl
  have e2 : p.toSpec.height = p.height := rfl
  rw [e1, e2, ← hu]
  simp [Spec.GrayScale.values, value_eq]

/-- C10, grey-scale image, as an equation of `Option`s. -/
theorem c10_grayScale_fast_eq (L : Limits) (p : JBIG2.GrayScale.Params) (r : JBIG2.Reader)
    (hL : p.mmr = true → checkBitmapSize L p.width p.height .mmr r.pos = .ok ()) :
    (match JBIG2.GrayScale.decode L p r with
      | .ok planes => some ((List.range p.height).map fun y => (List.range p.width).map fun x =>
          JBIG2.GrayScale.value planes x y)
      | .error _ => none) = Spec.GrayScale.decode p.toSpec (segment r.data r.pos r.stop) := by
  have h := c10_grayScale_fast_rel L p r hL
  revert h
  generalize JBIG2.GrayScale.decode L p r = A
  generalize Spec.GrayScale.decode _ _ = B
  rcases A with e | planes <;> rcases B with _ | gi <;> simp only [eRel_error_none, eRel_ok_some,
    eRel_ok_none, eRel_error_some, imp_self, reduceCtorEq]
  intro h; rw [h]

end GrayScale

/-! ## 3. The halftone region (6.6.5) -/

section Halftone

open JBIG2.Spec.Halftone (Params cellX cellY outside)

/-- `skipMask.row` keeps the size. -/
theorem skipMask_row_dims (p : Params) (mg : Nat) : ∀ (n ng : Nat) (b : JBIG2.Bitmap),
    (JBIG2.Halftone.skipMask.row p mg ng n b).width = b.width ∧
      (JBIG2.Halftone.skipMask.row p mg ng n b).height = b.height
  | 0, _, _ => ⟨rfl, rfl⟩
  | n + 1, ng, b => by
    rw [JBIG2.Halftone.skipMask_row_succ]
    obtain ⟨h1, h2⟩ := skipMask_row_dims p mg n (ng + 1) _
    rw [h1, h2]
    split <;> simp

/-- The pixels of `skipMask.row`: the cells `ng … ng + n − 1` of grid row `mg` are set when
their pattern lies outside the region. -/
theorem skipMask_row_get (p : Params) (mg : Nat) : ∀ (n ng : Nat) (b : JBIG2.Bitmap) (x y : Nat),
    (JBIG2.Halftone.skipMask.row p mg ng n b).get x y =
      (b.get x y || decide (y = mg ∧ ng ≤ x ∧ x < ng + n ∧ x < b.width ∧ y < b.height) &&
        outside p (cellX p y x) (cellY p y x))
  | 0, ng, b, x, y => by
    rw [decide_eq_false (by omega)]; simp only [Bool.false_and, Bool.or_false]; rfl
  | n + 1, ng, b, x, y => by
    rw [JBIG2.Halftone.skipMask_row_succ, skipMask_row_get p mg n (ng + 1) _ x y]
    have hb1 : ∀ c : Bool, (if c then b.set ng mg true else b).width = b.width ∧
        (if c then b.set ng mg true else b).height = b.height := by
      intro c; cases c <;> simp
    rw [(hb1 _).1, (hb1 _).2]
    have hg : (if outside p (cellX p mg ng) (cellY p mg ng) then b.set ng mg true else b).get x y =
        (b.get x y || decide (x = ng ∧ y = mg ∧ x < b.width ∧ y < b.height) &&
          outside p (cellX p y x) (cellY p y x)) := by
      by_cases hc : x = ng ∧ y = mg
      · obtain ⟨rfl, rfl⟩ := hc
        cases hO : outside p (cellX p y x) (cellY p y x)
        · simp
        · simp only [↓reduceIte, JBIG2.Bitmap.get_set, true_and, Bool.and_true]
          by_cases hin : x < b.width ∧ y < b.height
          · simp [hin]
          · simp [hin]
      · have : (if outside p (cellX p mg ng) (cellY p mg ng) then b.set ng mg true else b).get x y
            = b.get x y := by
          split
          · rw [JBIG2.Bitmap.get_set, ite_eq_right (by omega)]
          · rfl
        rw [this, decide_eq_false (by omega)]
        simp
    rw [hg]
    by_cases h1 : x = ng ∧ y = mg ∧ x < b.width ∧ y < b.height
    · rw [decide_eq_true h1, decide_eq_true (by omega : y = mg ∧ ng ≤ x ∧ x < ng + (n + 1) ∧
        x < b.width ∧ y < b.height), decide_eq_false (by omega : ¬ (y = mg ∧ ng + 1 ≤ x ∧
        x < ng + 1 + n ∧ x < b.width ∧ y < b.height))]
      simp
    · rw [decide_eq_false h1]
      by_cases h2 : y = mg ∧ ng + 1 ≤ x ∧ x < ng + 1 + n ∧ x < b.width ∧ y < b.height
      · rw [decide_eq_true h2, decide_eq_true (by omega : y = mg ∧ ng ≤ x ∧ x < ng + (n + 1) ∧
          x < b.width ∧ y < b.height)]
        simp
      · rw [decide_eq_false h2, decide_eq_false (by omega : ¬ (y = mg ∧ ng ≤ x ∧ x < ng + (n + 1) ∧
          x < b.width ∧ y < b.height))]
        simp

/-- `skipMask.rows` keeps the size. -/
theorem skipMask_rows_dims (p : Params) : ∀ (n mg : Nat) (b : JBIG2.Bitmap),
    (JBIG2.Halftone.skipMask.rows p mg n b).width = b.width ∧
      (JBIG2.Halftone.skipMask.rows p mg n b).height = b.height
  | 0, _, _ => ⟨rfl, rfl⟩
  | n + 1, mg, b => by
    rw [JBIG2.Halftone.skipMask.rows]
    obtain ⟨h1, h2⟩ := skipMask_rows_dims p n (mg + 1) _
    obtain ⟨k1, k2⟩ := skipMask_row_dims p mg p.gridWidth 0 b
    exact ⟨h1.trans k1, h2.trans k2⟩

/-- The pixels of `skipMask.rows`: the cells of grid rows `mg … mg + n − 1`. -/
theorem skipMask_rows_get (p : Params) : ∀ (n mg : Nat) (b : JBIG2.Bitmap) (x y : Nat),
    (JBIG2.Halftone.skipMask.rows p mg n b).get x y =
      (b.get x y || decide (mg ≤ y ∧ y < mg + n ∧ x < p.gridWidth ∧ x < b.width ∧
        y < b.height) && outside p (cellX p y x) (cellY p y x))
  | 0, mg, b, x, y => by
    rw [decide_eq_false (by omega)]; simp [JBIG2.Halftone.skipMask.rows]
  | n + 1, mg, b, x, y => by
    obtain ⟨k1, k2⟩ := skipMask_row_dims p mg p.gridWidth 0 b
    rw [JBIG2.Halftone.skipMask.rows, skipMask_rows_get p n (mg + 1) _ x y, k1, k2,
      skipMask_row_get]
    by_cases h1 : y = mg ∧ 0 ≤ x ∧ x < 0 + p.gridWidth ∧ x < b.width ∧ y < b.height
    · rw [decide_eq_true h1, decide_eq_true (by omega : mg ≤ y ∧ y < mg + (n + 1) ∧
        x < p.gridWidth ∧ x < b.width ∧ y < b.height), decide_eq_false (by omega : ¬ (mg + 1 ≤ y ∧
        y < mg + 1 + n ∧ x < p.gridWidth ∧ x < b.width ∧ y < b.height))]
      simp
    · rw [decide_eq_false h1]
      by_cases h2 : mg + 1 ≤ y ∧ y < mg + 1 + n ∧ x < p.gridWidth ∧ x < b.width ∧ y < b.height
      · rw [decide_eq_true h2, decide_eq_true (by omega : mg ≤ y ∧ y < mg + (n + 1) ∧
          x < p.gridWidth ∧ x < b.width ∧ y < b.height)]
        simp
      · rw [decide_eq_false h2, decide_eq_false (by omega : ¬ (mg ≤ y ∧ y < mg + (n + 1) ∧
          x < p.gridWidth ∧ x < b.width ∧ y < b.height))]
        simp

/-- HSKIP: the fast skip mask (`Bitmap.set` per cell) abstracts to the specification's. -/
theorem skipMask_toSpec (p : Params) :
    (JBIG2.Halftone.skipMask p).toSpec = Spec.Halftone.skipMask p := by
  obtain ⟨d1, d2⟩ := skipMask_rows_dims p p.gridHeight 0
    (JBIG2.Bitmap.alloc p.gridWidth p.gridHeight false)
  refine Spec.Bitmap.ext (JBIG2.Bitmap.toSpec_wf _) (Spec.Bitmap.wf_ofFn _ _ _) d1 d2 ?_
  intro x y _ _
  rw [JBIG2.Bitmap.toSpec_get, Spec.Halftone.skipMask, Spec.Bitmap.get_ofFn,
    JBIG2.Halftone.skipMask, skipMask_rows_get, JBIG2.Bitmap.get_alloc]
  rw [Bool.and_false, Bool.false_or]
  have e1 : (JBIG2.Bitmap.alloc p.gridWidth p.gridHeight false).width = p.gridWidth := rfl
  have e2 : (JBIG2.Bitmap.alloc p.gridWidth p.gridHeight false).height = p.gridHeight := rfl
  by_cases h : x < p.gridWidth ∧ y < p.gridHeight
  · rw [decide_eq_true h, decide_eq_true (by omega : 0 ≤ y ∧ y < 0 + p.gridHeight ∧
      x < p.gridWidth ∧ x < (JBIG2.Bitmap.alloc p.gridWidth p.gridHeight false).width ∧
      y < (JBIG2.Bitmap.alloc p.gridWidth p.gridHeight false).height)]
  · rw [decide_eq_false h, decide_eq_false (by omega : ¬ (0 ≤ y ∧ y < 0 + p.gridHeight ∧
      x < p.gridWidth ∧ x < (JBIG2.Bitmap.alloc p.gridWidth p.gridHeight false).width ∧
      y < (JBIG2.Bitmap.alloc p.gridWidth p.gridHeight false).height))]

/-- Table 23: the fast grey-scale parameters abstract to the specification's. -/
theorem grayParams_toSpec (p : Params) (n : Nat) :
    (JBIG2.Halftone.grayParams p n).toSpec = Spec.Halftone.grayParams p n := by
  unfold JBIG2.Halftone.grayParams Spec.Halftone.grayParams JBIG2.GrayScale.Params.toSpec
  cases p.enableSkip <;> simp [skipMask_toSpec]

/-- The patterns, abstracted, read at one index. -/
theorem getElem?_map_toSpec (pats : Array JBIG2.Bitmap) (v : Nat) :
    (pats.toList.map JBIG2.Bitmap.toSpec)[v]? = pats[v]?.map JBIG2.Bitmap.toSpec := by
  simp

/-- One grid row (C5 per placement): the fast `renderRow` and the specification's over the
values of the cells `ng … ng + n − 1` both fail (a value with no pattern) or both succeed with
equal regions through `toSpec`. -/
theorem renderRow_rel (p : Params) (pats : Array JBIG2.Bitmap) (planes : List JBIG2.Bitmap)
    (o mg : Nat) : ∀ (n ng : Nat) (b : JBIG2.Bitmap),
    ERel (fun (b : JBIG2.Bitmap) B => b.toSpec = B)
      (JBIG2.Halftone.renderRow p pats planes o mg ng n b)
      (Spec.Halftone.renderRow p (pats.toList.map JBIG2.Bitmap.toSpec) mg ng
        ((List.range' ng n).map fun x => JBIG2.GrayScale.value planes x mg) b.toSpec)
  | 0, ng, b => by
    simp [show JBIG2.Halftone.renderRow p pats planes o mg ng 0 b = .ok b from rfl,
      Spec.Halftone.renderRow]
  | n + 1, ng, b => by
    rw [List.range'_succ, List.map_cons, JBIG2.Halftone.renderRow_succ, Spec.Halftone.renderRow,
      getElem?_map_toSpec]
    cases pats[JBIG2.GrayScale.value planes ng mg]? with
    | none => simp
    | some pat =>
      simp only [Option.map_some]
      rw [← JBIG2.Bitmap.c5_combine]
      exact renderRow_rel p pats planes o mg n (ng + 1) _

/-- The grid rows `mg … mg + n − 1`, row by row. -/
theorem renderRows_rel (p : Params) (pats : Array JBIG2.Bitmap) (planes : List JBIG2.Bitmap)
    (o : Nat) : ∀ (n mg : Nat) (b : JBIG2.Bitmap),
    ERel (fun (b : JBIG2.Bitmap) B => b.toSpec = B)
      (JBIG2.Halftone.renderRows p pats planes o mg n b)
      (Spec.Halftone.renderRows p (pats.toList.map JBIG2.Bitmap.toSpec) mg
        ((List.range' mg n).map fun y => (List.range' 0 p.gridWidth).map fun x =>
          JBIG2.GrayScale.value planes x y) b.toSpec)
  | 0, mg, b => by simp [JBIG2.Halftone.renderRows, Spec.Halftone.renderRows]
  | n + 1, mg, b => by
    rw [List.range'_succ, List.map_cons, JBIG2.Halftone.renderRows, Spec.Halftone.renderRows]
    have h := renderRow_rel p pats planes o mg p.gridWidth 0 b
    revert h
    generalize JBIG2.Halftone.renderRow p pats planes o mg 0 p.gridWidth b = A
    generalize Spec.Halftone.renderRow _ _ _ _ _ _ = B
    rcases A with e | b' <;> rcases B with _ | B' <;>
      simp only [eRel_error_none, eRel_ok_some, eRel_ok_none, eRel_error_some, imp_self,
        false_implies]
    intro hb
    subst hb
    exact renderRows_rel p pats planes o n (mg + 1) b'

/-- **C10, halftone region (procedure level).** The fast decoder and the specification (on the
patterns abstracted and the reader's coded bytes) both fail or both succeed with equal regions
through `toSpec`. On the MMR path the grid must pass the size check of `Mmr.decodeTerminated`
(`decodeRegion` checks it first). -/
theorem c10_halftone_fast_rel (L : Limits) (p : Params) (pats : Array JBIG2.Bitmap)
    (r : JBIG2.Reader)
    (hL : p.mmr = true → checkBitmapSize L p.gridWidth p.gridHeight .mmr r.pos = .ok ()) :
    ERel (fun (b : JBIG2.Bitmap) B => b.toSpec = B) (JBIG2.Halftone.decode L p pats r)
      (Spec.Halftone.decode p (pats.toList.map JBIG2.Bitmap.toSpec)
        (segment r.data r.pos r.stop)) := by
  unfold JBIG2.Halftone.decode Spec.Halftone.decode
  have hlen : (pats.toList.map JBIG2.Bitmap.toSpec).length = pats.size := by simp
  rw [hlen]
  by_cases hz : pats.size = 0
  · simp [hz]
  · simp only [hz, ↓reduceIte]
    have hg := c10_grayScale_fast_rel L (JBIG2.Halftone.grayParams p pats.size) r hL
    rw [grayParams_toSpec] at hg
    revert hg
    generalize JBIG2.GrayScale.decode _ _ _ = A
    generalize Spec.GrayScale.decode _ _ = B
    rcases A with e | planes <;> rcases B with _ | gi <;>
      simp only [eRel_error_none, eRel_ok_some, eRel_ok_none, eRel_error_some, imp_self,
        false_implies]
    intro hgi
    subst hgi
    rw [← JBIG2.Bitmap.toSpec_alloc]
    simp only [List.range_eq_range']
    exact renderRows_rel p pats planes r.pos p.gridHeight 0 _

/-- C10, halftone region, as an equation of `Option`s. -/
theorem c10_halftone_fast_eq (L : Limits) (p : Params) (pats : Array JBIG2.Bitmap)
    (r : JBIG2.Reader)
    (hL : p.mmr = true → checkBitmapSize L p.gridWidth p.gridHeight .mmr r.pos = .ok ()) :
    (match JBIG2.Halftone.decode L p pats r with
      | .ok b => some b.toSpec
      | .error _ => none) =
      Spec.Halftone.decode p (pats.toList.map JBIG2.Bitmap.toSpec) (segment r.data r.pos r.stop) := by
  have h := c10_halftone_fast_rel L p pats r hL
  revert h
  generalize JBIG2.Halftone.decode L p pats r = A
  generalize Spec.Halftone.decode _ _ _ = B
  rcases A with e | b <;> rcases B with _ | B <;> simp only [eRel_error_none, eRel_ok_some,
    eRel_ok_none, eRel_error_some, imp_self, reduceCtorEq]
  intro h; rw [h]

/-- The limits `JBIG2.Halftone.decodeRegion` checks (the specification has none), for `n`
patterns of the size of the dictionary header `pd`: HGW · HGH ≤ `maxGridCells`, HNUMPATS ≤
`maxPatterns`, the grid (`HGW × HGH`) and region (`HBW × HBH`) sizes, the work ≤ `maxWork`. -/
def HalftoneLimitsOk (L : Limits) (hdr : HalftoneHeader) (pd : PatternDictHeader) (n o : Nat) :
    Prop :=
  L.check .gridCells (hdr.gridWidth * hdr.gridHeight) .halftone o = .ok () ∧
    L.check .patterns n .halftone o = .ok () ∧
    checkBitmapSize L hdr.gridWidth hdr.gridHeight .halftone o = .ok () ∧
    checkBitmapSize L hdr.region.width hdr.region.height .halftone o = .ok () ∧
    L.check .work (JBIG2.Halftone.work (Params.ofHeader hdr pd) n) .halftone o = .ok ()

/-- **C10, halftone region (segment level).** For patterns of the size of the dictionary
header `pd` (`patternDict_decodeRegion_dims`), `decodeRegion` and the specification
(`Params.ofHeader hdr pd`, the patterns abstracted, the segment's coded bytes) are
`BRel`-related: both succeed with equal regions (through `toSpec`), or both fail, or the fast
decoder failed on a limit (`HalftoneLimitsOk` false). -/
theorem c10_halftone_decodeRegion_brel (L : Limits) (hdr : HalftoneHeader)
    (pd : PatternDictHeader) (pats : Array JBIG2.Bitmap) (r : JBIG2.Reader)
    (hpd : ∀ pat ∈ pats, pat.width = pd.width ∧ pat.height = pd.height) :
    BRel (fun _ => ¬ HalftoneLimitsOk L hdr pd pats.size r.pos)
      (fun (b : JBIG2.Bitmap) B => b.toSpec = B)
      (JBIG2.Halftone.decodeRegion L hdr pats r)
      (Spec.Halftone.decode (Params.ofHeader hdr pd) (pats.toList.map JBIG2.Bitmap.toSpec)
        (segment r.data r.pos r.stop)) := by
  unfold JBIG2.Halftone.decodeRegion
  simp only [bind, Except.bind]
  cases h1 : L.check .gridCells (hdr.gridWidth * hdr.gridHeight) .halftone r.pos with
  | error e => exact bRel_error (fun h => by have := h1.symm.trans h.1; cases this) e _
  | ok u =>
    simp only
    cases h0 : pats[0]? with
    | none =>
      have hz : pats.size = 0 := by
        rw [Array.getElem?_eq_none_iff] at h0; omega
      have hs : Spec.Halftone.decode (Params.ofHeader hdr pd)
          (pats.toList.map JBIG2.Bitmap.toSpec) (segment r.data r.pos r.stop) = none := by
        unfold Spec.Halftone.decode; simp [hz]
      rw [hs]
      trivial
    | some pat0 =>
      have hm : pat0 ∈ pats := Array.mem_of_getElem? h0
      obtain ⟨hw, hh⟩ := hpd pat0 hm
      simp only [hw, hh, JBIG2.Halftone.paramsOf_eq]
      cases h2 : L.check .patterns pats.size .halftone r.pos with
      | error e => exact bRel_error (fun h => by have := h2.symm.trans h.2.1; cases this) e _
      | ok u =>
        simp only
        cases h3 : checkBitmapSize L (Params.ofHeader hdr pd).gridWidth
            (Params.ofHeader hdr pd).gridHeight .halftone r.pos with
        | error e =>
          exact bRel_error (fun h => by have := h3.symm.trans h.2.2.1; cases this) e _
        | ok u =>
          simp only
          cases h4 : checkBitmapSize L (Params.ofHeader hdr pd).width
              (Params.ofHeader hdr pd).height .halftone r.pos with
          | error e =>
            exact bRel_error (fun h => by have := h4.symm.trans h.2.2.2.1; cases this) e _
          | ok u =>
            simp only
            cases h5 : L.check .work (JBIG2.Halftone.work (Params.ofHeader hdr pd) pats.size)
                .halftone r.pos with
            | error e =>
              exact bRel_error (fun h => by have := h5.symm.trans h.2.2.2.2; cases this) e _
            | ok u =>
              simp only
              exact bRel_of_eRel (c10_halftone_fast_rel L _ pats r
                (fun _ => checkBitmapSize_stage h3 .mmr r.pos))

/-- C10 soundness at the segment level: a successful `decodeRegion` returns the region the
specification decodes (patterns of the dictionary's size). -/
theorem c10_halftone_decodeRegion (L : Limits) (hdr : HalftoneHeader) (pd : PatternDictHeader)
    (pats : Array JBIG2.Bitmap) (r : JBIG2.Reader)
    (hpd : ∀ pat ∈ pats, pat.width = pd.width ∧ pat.height = pd.height) {b : JBIG2.Bitmap}
    (h : JBIG2.Halftone.decodeRegion L hdr pats r = .ok b) :
    Spec.Halftone.decode (Params.ofHeader hdr pd) (pats.toList.map JBIG2.Bitmap.toSpec)
      (segment r.data r.pos r.stop) = some b.toSpec := by
  have hb := c10_halftone_decodeRegion_brel L hdr pd pats r hpd
  rw [h] at hb
  revert hb
  generalize Spec.Halftone.decode _ _ _ = B
  rcases B with _ | B <;> simp only [bRel_ok_none, bRel_ok_some, false_implies]
  intro e; rw [e]

/-- C10 completeness at the segment level (rule 5): within the limits, `decodeRegion`
succeeds whenever the specification decodes the region, with its bitmap. -/
theorem c10_halftone_decodeRegion_complete (L : Limits) (hdr : HalftoneHeader)
    (pd : PatternDictHeader) (pats : Array JBIG2.Bitmap) (r : JBIG2.Reader)
    (hpd : ∀ pat ∈ pats, pat.width = pd.width ∧ pat.height = pd.height)
    (hok : HalftoneLimitsOk L hdr pd pats.size r.pos) {B : Spec.Bitmap}
    (hs : Spec.Halftone.decode (Params.ofHeader hdr pd) (pats.toList.map JBIG2.Bitmap.toSpec)
      (segment r.data r.pos r.stop) = some B) :
    ∃ b, JBIG2.Halftone.decodeRegion L hdr pats r = .ok b ∧ b.toSpec = B := by
  have hb := c10_halftone_decodeRegion_brel L hdr pd pats r hpd
  rw [hs] at hb
  revert hb
  generalize JBIG2.Halftone.decodeRegion L hdr pats r = A
  rcases A with e | b <;> simp only [bRel_error_some, bRel_ok_some]
  · intro h; exact (h hok).elim
  · intro h; exact ⟨b, rfl, h⟩

/-- **C10 for a pattern dictionary and a halftone region referring to it** (the two segments'
coded bytes at readers `rp`, `rh`): when both fast `decodeRegion`s succeed, the specification
decodes the dictionary to the abstracted patterns and the region, from them, to the
abstracted bitmap. -/
theorem c10_decodeRegions (L : Limits) (pd : PatternDictHeader) (hdr : HalftoneHeader)
    (rp rh : JBIG2.Reader) {pats : Array JBIG2.Bitmap} {b : JBIG2.Bitmap}
    (hp : JBIG2.PatternDict.decodeRegion L pd rp = .ok pats)
    (hh : JBIG2.Halftone.decodeRegion L hdr pats rh = .ok b) :
    Spec.PatternDict.decode (Spec.PatternDict.Params.ofHeader pd)
        (segment rp.data rp.pos rp.stop) = some (pats.toList.map JBIG2.Bitmap.toSpec) ∧
      Spec.Halftone.decode (Params.ofHeader hdr pd) (pats.toList.map JBIG2.Bitmap.toSpec)
        (segment rh.data rh.pos rh.stop) = some b.toSpec :=
  ⟨c10_patternDict_decodeRegion L pd rp hp,
    c10_halftone_decodeRegion L hdr pd pats rh (patternDict_decodeRegion_dims L pd rp hp) hh⟩

end Halftone

end JBIG2.Spec.HalftoneEquiv
