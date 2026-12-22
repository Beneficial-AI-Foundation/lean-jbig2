import JBIG2.HalftoneSegment
import JBIG2Spec.Decode.Regions
import JBIG2Spec.HalftoneEquiv

/-!
# Pattern dictionaries and halftone segments

Plan.md §§4–5 (C10 and C11), T.88 (08/2018) 6.6, 6.7, 7.4.4, 7.4.5 and Annex C.
The specification carries errors through MMR planes and grid placement. Each
MMR plane starts on a byte boundary, so the absolute offset of a failure is
recoverable from the segment end and the number of bits left at the plane start.
The simulations compare every error field and abstract successes to pixels.
-/

namespace JBIG2.Spec

/-- A pattern dictionary with HPATS in increasing grey-value order. -/
structure PatternDictionary where
  /-- Pattern dictionary data header. -/
  header : PatternDictHeader
  /-- Patterns cut from the collective bitmap. -/
  patterns : List Bitmap

/-- The retention charge, rounding each row of each pattern up to whole bytes. -/
def PatternDictionary.bytes (pd : PatternDictionary) : Nat :=
  pd.patterns.foldl (fun n b => n + JBIG2.Bitmap.strideOf b.width * b.height) 0

end JBIG2.Spec

/-- Preserve the header and abstract each pattern in HPATS. -/
def JBIG2.PatternDictionary.toSpec (pd : JBIG2.PatternDictionary) :
    JBIG2.Spec.PatternDictionary :=
  ⟨pd.header, pd.patterns.toList.map JBIG2.Bitmap.toSpec⟩

/-- The packed-byte retention charge is unchanged on abstraction. -/
theorem JBIG2.PatternDictionary.toSpec_bytes (pd : JBIG2.PatternDictionary) :
    pd.toSpec.bytes = pd.bytes := by
  simp [toSpec, Spec.PatternDictionary.bytes, bytes, List.foldl_map, Bitmap.size_eq]

namespace JBIG2.Spec

open HalftoneEquiv
open MQEquiv (segment init_sim freshContexts_rel)

private def collectiveE (L : Limits) (p : PatternDict.Params) (r : Reader) :
    Except Error Bitmap :=
  if p.mmr then decodeGenericMMR L p.collectiveWidth p.height r
  else
    match Generic.decodeFresh (PatternDict.genericParams p) (segment r.data r.pos r.stop) with
    | none => .error (Error.malformed .patternDict r.pos p.template 1)
    | some b => .ok b

private def patternsE (L : Limits) (hd : PatternDictHeader) (r : Reader) :
    Except Error (List Bitmap) := do
  let p := PatternDict.Params.ofHeader hd
  L.check .patterns p.count .patternDict r.pos
  checkBitmapSize L p.collectiveWidth p.height .patternDict r.pos
  let b ← collectiveE L p r
  pure ((List.range p.count).map (PatternDict.cut p b))

/-- Pattern dictionary segment (7.4.4) including pattern count and size limits. -/
def decodePatternDictSegment (L : Limits) (data : Reader) : Except Error PatternDictionary := do
  let (hd, r) ← parsePatternDictHeader data
  hd.checkMMR data
  let pats ← patternsE L hd r
  pure ⟨hd, pats⟩

private theorem collectiveE_eq (L : Limits) (p : PatternDict.Params) (r : Reader) :
    (JBIG2.PatternDict.collective L p r).map JBIG2.Bitmap.toSpec = collectiveE L p r := by
  unfold JBIG2.PatternDict.collective collectiveE
  split
  · rw [← decodeGenericMMR_eq]
    cases JBIG2.Mmr.decode L p.collectiveWidth p.height r <;> rfl
  · let gp := JBIG2.PatternDict.genericParams p
    have he : (JBIG2.Generic.decode gp (JBIG2.MQ.Dec.ofReader r
        (JBIG2.MQ.freshContexts (JBIG2.Generic.contextCount gp)))).map (fun x => x.1.toSpec) =
        Generic.decodeFresh (PatternDict.genericParams p) (segment r.data r.pos r.stop) :=
      GenericEquiv.c6_generic_fast_eq gp (init_sim r.data r.pos r.stop _ _ (freshContexts_rel _))
    rw [← he]
    unfold gp
    simp only
    cases JBIG2.Generic.decode (JBIG2.PatternDict.genericParams p)
      (JBIG2.MQ.Dec.ofReader r (JBIG2.MQ.freshContexts
        (JBIG2.Generic.contextCount (JBIG2.PatternDict.genericParams p)))) <;> rfl

private theorem patternsE_eq (L : Limits) (hd : PatternDictHeader) (r : Reader) :
    (JBIG2.PatternDict.decodeRegion L hd r).map (fun a => a.toList.map JBIG2.Bitmap.toSpec) =
      patternsE L hd r := by
  unfold JBIG2.PatternDict.decodeRegion patternsE JBIG2.PatternDict.decode
  simp only [bind, Except.bind, pure, Except.pure, ← collectiveE_eq]
  generalize PatternDict.Params.ofHeader hd = p
  cases L.check .patterns p.count .patternDict r.pos with
  | error => rfl
  | ok =>
    cases checkBitmapSize L p.collectiveWidth p.height .patternDict r.pos with
    | error => rfl
    | ok =>
      cases JBIG2.PatternDict.collective L p r with
      | error => rfl
      | ok coll => simp [Except.map, cutAll_toList, List.range_eq_range', cut_toSpec]

/-- C10 at the dictionary segment boundary, including every failure. -/
theorem decodePatternDictSegment_eq (L : Limits) (data : Reader) :
    (JBIG2.decodePatternDictSegment L data).map JBIG2.PatternDictionary.toSpec =
      decodePatternDictSegment L data := by
  unfold JBIG2.decodePatternDictSegment decodePatternDictSegment
  simp only [bind, Except.bind, pure, Except.pure, ← patternsE_eq]
  cases parsePatternDictHeader data with
  | error => rfl
  | ok z =>
    simp only
    cases z.1.checkMMR data
    · rfl
    simp only
    cases JBIG2.PatternDict.decodeRegion L z.1 z.2 <;> rfl

/-! ## Grey-scale decoding with precise errors -/

private def mmrPlanesE (w h stop : Nat) : Nat → List Bool → Except Error (List Bitmap)
  | 0, _ => .ok []
  | n + 1, bits =>
    match Mmr.decodeTerminated w h bits with
    | .error e => .error { e with offset := e.offset + (stop - bits.length / 8) }
    | .ok (b, rest) => (mmrPlanesE w h stop n rest).map (b :: ·)

private theorem mmrPlanesE_eq (L : Limits) (w h : Nat)
    (hc : ∀ o, checkBitmapSize L w h .mmr o = .ok ()) (n : Nat) (r : Reader) :
    (JBIG2.GrayScale.mmrPlanes L w h n r).map (fun x => x.1.map JBIG2.Bitmap.toSpec) =
      mmrPlanesE w h r.stop n (BitReader.ofReader r .mmr).remBits := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    have he := MmrEquiv.c7_mmr_fast_eq_terminated L w h r (hc r.pos)
    have hp : r.stop - (BitReader.ofReader r .mmr).remBits.length / 8 = r.pos := by
      rw [BitReader.length_remBits]
      have := r.pos_le
      simp only [BitReader.bitsLeft, BitReader.ofReader]
      omega
    rw [JBIG2.GrayScale.mmrPlanes, mmrPlanesE]
    generalize JBIG2.Mmr.decodeTerminated L w h r = X at he ⊢
    generalize Mmr.decodeTerminated w h (BitReader.ofReader r .mmr).remBits = Y at he ⊢
    rcases X with e | ⟨b, r'⟩ <;> rcases Y with e' | ⟨B, rest⟩ <;>
      simp only [MmrEquiv.ERel] at he
    · rw [he, hp]; rfl
    · obtain ⟨rfl, rfl, _, hs⟩ := he
      simp only
      rw [← hs, ← ih]
      cases JBIG2.GrayScale.mmrPlanes L w h n r' <;> rfl

private theorem arith_error (gp : JBIG2.Generic.Params) (o n : Nat) (d : JBIG2.MQ.Dec)
    (e : Error) (he : JBIG2.GrayScale.arithPlanes gp o n d = .error e) :
    e = Error.malformed .halftone o gp.gbTemplate 1 := by
  induction n generalizing d with
  | zero => cases he
  | succ n ih =>
    rw [JBIG2.GrayScale.arithPlanes] at he
    split at he
    · cases he; rfl
    · split at he
      · cases he; exact ih _ (by assumption)
      · cases he

private def codedE (p : GrayScale.Params) (r : Reader) : Except Error (List Bitmap) :=
  if p.mmr then mmrPlanesE p.width p.height r.stop p.bpp (BitReader.ofReader r .mmr).remBits
  else
    match GrayScale.codedPlanes p (segment r.data r.pos r.stop) with
    | some cs => .ok cs
    | none => .error (Error.malformed .halftone r.pos p.template 1)

private theorem codedE_eq (L : Limits) (p : JBIG2.GrayScale.Params) (r : Reader)
    (hc : ∀ o, checkBitmapSize L p.width p.height .mmr o = .ok ()) :
    (JBIG2.GrayScale.codedPlanes L p r).map (List.map JBIG2.Bitmap.toSpec) =
      codedE p.toSpec r := by
  unfold codedE
  have hm : p.toSpec.mmr = p.mmr := rfl
  rw [hm]
  split
  · rename_i hm
    simp only [JBIG2.GrayScale.codedPlanes, hm, ↓reduceIte]
    change _ = mmrPlanesE p.width p.height r.stop p.bpp _
    rw [← mmrPlanesE_eq L _ _ hc]
    cases JBIG2.GrayScale.mmrPlanes L p.width p.height p.bpp r <;> rfl
  · rename_i hm
    have hr := codedPlanes_rel L p r (fun _ => hc)
    cases he : JBIG2.GrayScale.codedPlanes L p r with
    | error e =>
      rw [he] at hr
      rw [hr.error_iff.mp ⟨e, rfl⟩]
      simp only [JBIG2.GrayScale.codedPlanes, hm, Bool.false_eq_true, ↓reduceIte] at he
      split at he
      · cases he
        rename_i e' hx
        rw [arith_error _ _ _ _ _ hx]
        rfl
      · cases he
    | ok cs =>
      rw [he] at hr
      obtain ⟨xs, hx, hx', _⟩ := hr.of_ok
      rw [hx, ← hx']; rfl

private def grayE (p : GrayScale.Params) (r : Reader) : Except Error (List Bitmap) :=
  (codedE p r).map (GrayScale.ungray p.width p.height none)

private theorem grayE_eq (L : Limits) (p : JBIG2.GrayScale.Params) (r : Reader)
    (hc : ∀ o, checkBitmapSize L p.width p.height .mmr o = .ok ()) :
    (JBIG2.GrayScale.decode L p r).map (List.map JBIG2.Bitmap.toSpec) =
      grayE p.toSpec r := by
  unfold grayE JBIG2.GrayScale.decode
  rw [← codedE_eq L p r hc]
  have hr := codedPlanes_rel L p r (fun _ => hc)
  cases he : JBIG2.GrayScale.codedPlanes L p r with
  | error => rfl
  | ok cs =>
    rw [he] at hr
    obtain ⟨_, _, _, hd⟩ := hr.of_ok
    exact congrArg Except.ok (ungray_toSpec p.width p.height none cs (by simp) hd)

/-! ## Placing the grid -/

private def renderRowE (p : Halftone.Params) (pats planes : List Bitmap) (o mg : Nat) :
    Nat → Nat → Bitmap → Except Error Bitmap
  | _, 0, b => .ok b
  | ng, n + 1, b =>
    let v := GrayScale.value planes ng mg
    match pats[v]? with
    | none => .error (Error.malformed .halftone o v 3)
    | some pat =>
      renderRowE p pats planes o mg (ng + 1) n
        (b.combine pat (Halftone.cellX p mg ng) (Halftone.cellY p mg ng) p.combOp)

private def renderRowsE (p : Halftone.Params) (pats planes : List Bitmap) (o : Nat) :
    Nat → Nat → Bitmap → Except Error Bitmap
  | _, 0, b => .ok b
  | mg, n + 1, b =>
    match renderRowE p pats planes o mg 0 p.gridWidth b with
    | .error e => .error e
    | .ok result => renderRowsE p pats planes o (mg + 1) n result

private theorem renderRowE_eq (p : Halftone.Params) (pats : Array JBIG2.Bitmap)
    (planes : List JBIG2.Bitmap) (o mg ng n : Nat) (b : JBIG2.Bitmap) :
    (JBIG2.Halftone.renderRow p pats planes o mg ng n b).map JBIG2.Bitmap.toSpec =
      renderRowE p (pats.toList.map JBIG2.Bitmap.toSpec) (planes.map JBIG2.Bitmap.toSpec).reverse
        o mg ng n b.toSpec := by
  induction n generalizing ng b with
  | zero => rfl
  | succ n ih =>
    simp only [JBIG2.Halftone.renderRow_succ, renderRowE, ← value_eq, getElem?_map_toSpec]
    cases pats[JBIG2.GrayScale.value planes ng mg]? with
    | none => rfl
    | some a =>
      simp only [Option.map_some, ← JBIG2.Bitmap.c5_combine]
      exact ih _ _

private theorem renderRowsE_eq (p : Halftone.Params) (pats : Array JBIG2.Bitmap)
    (planes : List JBIG2.Bitmap) (o mg n : Nat) (b : JBIG2.Bitmap) :
    (JBIG2.Halftone.renderRows p pats planes o mg n b).map JBIG2.Bitmap.toSpec =
      renderRowsE p (pats.toList.map JBIG2.Bitmap.toSpec) (planes.map JBIG2.Bitmap.toSpec).reverse
        o mg n b.toSpec := by
  induction n generalizing mg b with
  | zero => rfl
  | succ n ih =>
    rw [JBIG2.Halftone.renderRows, renderRowsE, ← renderRowE_eq]
    cases JBIG2.Halftone.renderRow p pats planes o mg 0 p.gridWidth b with
    | error => rfl
    | ok b' => exact ih _ b'

private def halftoneE (p : Halftone.Params) (pats : List Bitmap) (r : Reader) :
    Except Error Bitmap := do
  if pats.length = 0 then throw (Error.malformed .halftone r.pos 0 2)
  let planes ← grayE (Halftone.grayParams p pats.length) r
  renderRowsE p pats planes.reverse r.pos 0 p.gridHeight (Bitmap.new p.width p.height p.defPixel)

private theorem halftoneE_eq (L : Limits) (p : Halftone.Params) (pats : Array JBIG2.Bitmap)
    (r : Reader) (hc : checkBitmapSize L p.gridWidth p.gridHeight .halftone r.pos = .ok ()) :
    (JBIG2.Halftone.decode L p pats r).map JBIG2.Bitmap.toSpec =
      halftoneE p (pats.toList.map JBIG2.Bitmap.toSpec) r := by
  have hg := grayE_eq L (JBIG2.Halftone.grayParams p pats.size) r
    (fun o => checkBitmapSize_stage hc .mmr o)
  rw [grayParams_toSpec] at hg
  simp only [JBIG2.Halftone.decode, halftoneE, List.length_map, Array.length_toList,
    bind, Except.bind, ← hg]
  split
  · rfl
  · cases JBIG2.GrayScale.decode L (JBIG2.Halftone.grayParams p pats.size) r with
    | error => rfl
    | ok planes =>
      rw [← JBIG2.Bitmap.toSpec_alloc]
      exact renderRowsE_eq p pats planes _ _ _ _

private def checkedHalftone (L : Limits) (hd : HalftoneHeader) (pd : PatternDictionary)
    (r : Reader) : Except Error Bitmap := do
  L.check .gridCells (hd.gridWidth * hd.gridHeight) .halftone r.pos
  match pd.patterns[0]? with
  | none => throw (Error.malformed .halftone r.pos 0 2)
  | some first =>
    let p := Halftone.Params.ofHeader hd
      { pd.header with width := first.width, height := first.height }
    let count := pd.patterns.length
    L.check .patterns count .halftone r.pos
    checkBitmapSize L p.gridWidth p.gridHeight .halftone r.pos
    checkBitmapSize L p.width p.height .halftone r.pos
    let work := p.gridWidth * p.gridHeight *
      (1 + GrayScale.ceilLog2 count + p.patWidth * p.patHeight)
    L.check .work work .halftone r.pos
    halftoneE p pd.patterns r

/-- Halftone region segment (7.4.5). The first pattern supplies HPW and HPH.
For a decoded dictionary these are the dimensions recorded in its header. -/
def decodeHalftoneSegment (L : Limits) (data : Reader) (pd : PatternDictionary) :
    Except Error (RegionInfo × Bitmap) := do
  let (hd, r) ← parseHalftoneHeader data
  hd.flags.checkMMR data
  let b ← checkedHalftone L hd pd r
  pure (hd.region, b)

private theorem checkedHalftone_eq (L : Limits) (hd : HalftoneHeader)
    (pd : JBIG2.PatternDictionary) (r : Reader) :
    (JBIG2.Halftone.decodeRegion L hd pd.patterns r).map JBIG2.Bitmap.toSpec =
      checkedHalftone L hd pd.toSpec r := by
  simp only [JBIG2.Halftone.decodeRegion, checkedHalftone, JBIG2.PatternDictionary.toSpec,
    getElem?_map_toSpec, List.length_map, Array.length_toList, bind, Except.bind]
  cases L.check .gridCells (hd.gridWidth * hd.gridHeight) .halftone r.pos with
  | error => rfl
  | ok =>
    cases pd.patterns[0]? with
    | none => rfl
    | some first =>
      have hp : Halftone.Params.ofHeader hd
          { pd.header with width := first.toSpec.width, height := first.toSpec.height } =
          JBIG2.Halftone.paramsOf hd first.width first.height := rfl
      simp only [Option.map_some, hp, JBIG2.Halftone.work]
      generalize JBIG2.Halftone.paramsOf hd first.width first.height = p
      cases L.check .patterns pd.patterns.size .halftone r.pos with
      | error => rfl
      | ok =>
        cases hc : checkBitmapSize L p.gridWidth p.gridHeight .halftone r.pos with
        | error => rfl
        | ok u =>
          cases u
          cases checkBitmapSize L p.width p.height .halftone r.pos with
          | error => rfl
          | ok =>
            cases L.check .work (p.gridWidth * p.gridHeight *
                (1 + GrayScale.ceilLog2 pd.patterns.size + p.patWidth * p.patHeight))
                .halftone r.pos with
            | error => rfl
            | ok => exact halftoneE_eq L p pd.patterns r hc

/-- C10 at the halftone segment boundary. Agreement includes the first invalid
grey value, exact MMR offsets, limit failures and arbitrary supplied dictionaries. -/
theorem decodeHalftoneSegment_eq (L : Limits) (data : Reader) (pd : JBIG2.PatternDictionary) :
    (JBIG2.decodeHalftoneSegment L data pd).map (fun x => (x.1, x.2.toSpec)) =
      decodeHalftoneSegment L data pd.toSpec := by
  unfold JBIG2.decodeHalftoneSegment decodeHalftoneSegment
  simp only [bind, Except.bind, pure, Except.pure, ← checkedHalftone_eq]
  cases parseHalftoneHeader data with
  | error => rfl
  | ok z =>
    simp only
    cases z.1.flags.checkMMR data
    · rfl
    simp only
    cases JBIG2.Halftone.decodeRegion L z.1 pd.patterns z.2 <;> rfl

end JBIG2.Spec
