import JBIG2Spec.Decode.Symbols
import JBIG2Spec.HalftoneEquiv
import JBIG2Encode.Encode
import JBIG2Spec.SymbolDictRoundTrip
import JBIG2Spec.SymbolDictEquiv.Region
import JBIG2Spec.SegmentDataRoundTrip

/-!
# Single-symbol page dictionary round trip (Plan.md §§4 C12, 5.3, T.88 6.5 and 7.4.2)

The page encoder emits one direct symbol, with no input symbols and one true export
flag. The first height and width deltas equal the source dimensions. Both fit Annex A
under the page field bounds. The only work charge is the source area.
-/

namespace JBIG2.Encode.RoundTrip

open Spec.SymbolDictEquiv (sizesWork)
open Spec.SymbolDictRoundTrip (valid_iff symbolDict_roundTrip)

private theorem dimension_codable {n : Nat} (h : n < 2^32) : Text.intOk (n : Int) = true := by
  apply (Spec.TextRoundTrip.intOk_iff _).mpr
  change (n : Int).natAbs ≤ Spec.IntCode.maxMagnitude
  simp only [Int.natAbs_natCast, Spec.IntCode.maxMagnitude]
  omega

private theorem singleton (src : Spec.Bitmap) :
    SymbolDict.planOfAll 0 [src] =
      { classes := [⟨src.height, [⟨src, .direct⟩]⟩], exportFlags := [true] } := by
  simp [SymbolDict.planOfAll, SymbolDict.planOf, SymbolDict.groupClasses]

/-- A single well-formed symbol gives a valid plan at every representable page size. -/
theorem dictionary_valid {src : Spec.Bitmap} (hf : src.WF)
    (hw : src.width < 2^32) (hh : src.height < unknownPageHeight) :
    (SymbolDict.planOfAll 0 [src]).valid
      (Spec.SymbolDict.Params.ofHeader dictionaryHeader []) = true := by
  have hwf : SymbolDict.wf src = true := by
    simp only [SymbolDict.wf, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
    exact hf
  have ht := dimension_codable (n := src.height) (by unfold unknownPageHeight at hh; omega)
  have hd := dimension_codable hw
  rw [singleton]
  apply valid_iff.mpr
  refine ⟨rfl, ?_, rfl, rfl, ?_, rfl⟩
  · have hv : (Spec.Generic.validate (Spec.SymbolDict.genericParams
        (Spec.SymbolDict.Params.ofHeader dictionaryHeader []) src.width src.height)).isSome =
        true := rfl
    simp [SymbolDict.classesOk, SymbolDict.symsOk, SymbolDict.symOk, ht, hd, hwf, hv,
      show (Spec.SymbolDict.Params.ofHeader dictionaryHeader []).refAgg = false from rfl]
  · change ∀ r : Nat, r ∈ [0, 1] → Text.intOk r = true
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl) <;> decide

/-- The dictionary's sole new symbol is also its sole export. -/
theorem dictionary_roundTrip {src : Spec.Bitmap} (hf : src.WF)
    (hw : src.width < 2^32) (hh : src.height < unknownPageHeight) :
    Spec.SymbolDict.decodeArithFresh (Spec.SymbolDict.Params.ofHeader dictionaryHeader [])
      ((dictionaryData src).drop (serSymbolDictHeader dictionaryHeader).length) =
      some { exported := [src], newSymbols := [src], sizes := [(src.width, src.height)] } := by
  unfold dictionaryData
  rw [List.drop_left]
  rw [symbolDict_roundTrip (dictionary_valid hf hw hh) rfl, singleton]
  rfl

/-- The fixed header has one nominal template 3 AT pixel and 32-bit counts. -/
theorem dictionaryHeader_wf : SymbolDictHeaderWF dictionaryHeader := by
  refine ⟨?_, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, by decide, by decide⟩
  · unfold SymbolDictFlags.WF
    decide
  · change ∀ a ∈ [⟨2, -1⟩], ATPixel.WF a
    simp [ATPixel.WF]
  · simp [dictionaryHeader]

/-- The single symbol passes the dictionary counts and has a zero-bit ID. -/
theorem dictionary_checkDict {L : Limits} (hc : 1 ≤ L.maxSymbolsPerDict)
    (ht : 1 ≤ L.maxSymbolsTotal) (off : Nat) :
    JBIG2.SymbolDict.checkDict L dictionaryHeader 0 off = .ok () := by
  rw [Spec.SymbolDictEquiv.Region.checkDict_iff]
  unfold Spec.SymbolDictEquiv.Region.fits
  exact decide_eq_true ⟨hc, hc, ht, by decide⟩

/-- All checks needed by the dictionary region, after applying the segment work cap. -/
structure DictionaryBudget (L : Limits) (src : Spec.Bitmap) : Prop where
  perDict : 1 ≤ L.maxSymbolsPerDict
  total : 1 ≤ L.maxSymbolsTotal
  width : src.width ≤ L.maxSymbolSide
  height : src.height ≤ L.maxSymbolSide
  size : checkBitmapSize L src.width src.height .symbolDict = .ok ()
  work : src.width * src.height ≤ L.maxWork

/-- Derive the budget for the emitted segment from page and body guards. -/
theorem dictionary_budget {p : Page} {L : Limits} (hp : pageFits L p = true)
    (hc : 1 ≤ L.maxSymbolsPerDict) (ht : 1 ≤ L.maxSymbolsTotal)
    (hw : p.bitmap.width ≤ L.maxSymbolSide) (hh : p.bitmap.height ≤ L.maxSymbolSide)
    (ha : p.bitmap.width * p.bitmap.height ≤
      (L.forSegment (dictionaryData (sourceBitmap p)).length).maxWork) :
    DictionaryBudget (L.forSegment (dictionaryData (sourceBitmap p)).length) (sourceBitmap p) := by
  simp only [pageFits, decide_eq_true_eq] at hp
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, w, h, area, _⟩ := hp
  exact ⟨hc, ht, hw, hh, (checkBitmapSize_ok_iff _ _ _ _ _).mpr ⟨w, h, area⟩, ha⟩

private theorem reader_segment {r : Reader} {bytes : List UInt8} (h : Rd r bytes) :
    Spec.MQEquiv.segment r.data r.pos r.stop = bytes := by
  have hr := Spec.HalftoneEquiv.rd_segment r
  apply List.ext_getElem
  · exact (rd_remaining hr).symm.trans (rd_remaining h)
  · intro i hi hj
    exact Option.some.inj ((hr.2 i hi).symm.trans (h.2 i hj))

/-- Parse the serialised header and decode the arithmetic payload with limits. -/
theorem dictionary_region {src : Spec.Bitmap} {L : Limits} {r : Reader}
    (hf : src.WF) (hw : src.width < 2^32) (hh : src.height < unknownPageHeight)
    (hb : DictionaryBudget L src) (hd : Rd r (dictionaryData src)) :
    ∃ next res st, parseSymbolDictHeader r = .ok (dictionaryHeader, next) ∧
      JBIG2.SymbolDict.decodeRegion L dictionaryHeader #[] next = .ok (res, st) ∧
      res.toSpec =
        { exported := [src], newSymbols := [src], sizes := [(src.width, src.height)] } := by
  unfold dictionaryData at hd
  obtain ⟨next, hparse, hnext⟩ :=
    Spec.SegmentDataRoundTrip.rd_symbolDictHeader dictionaryHeader_wf hd
  have hs := dictionary_roundTrip hf hw hh
  unfold dictionaryData at hs
  rw [List.drop_left, ← reader_segment hnext] at hs
  obtain ⟨res, st, hreg, he⟩ := Spec.SymbolDictEquiv.c9_symbolDict_decodeRegion_complete
    L dictionaryHeader #[] next rfl rfl (dictionary_checkDict hb.perDict hb.total next.pos) hs
    (by simp only [List.mem_singleton]; rintro _ rfl; exact ⟨hb.width, hb.height, hb.size⟩)
    (by simpa [sizesWork] using hb.work)
  exact ⟨next, res, st, hparse, hreg, he⟩

private theorem dictionary_arith {L : Limits} {next : Reader}
    {res : JBIG2.SymbolDict.Result} {st : JBIG2.SymbolDict.ArithState}
    (hc : JBIG2.SymbolDict.checkDict L dictionaryHeader 0 next.pos = .ok ())
    (hr : JBIG2.SymbolDict.decodeRegion L dictionaryHeader #[] next = .ok (res, st)) :
    ∃ gb gr, SymbolSegment.decodeArith L dictionaryHeader #[] next none = .ok (res, gb, gr) := by
  let p := JBIG2.SymbolDict.Params.ofHeader dictionaryHeader #[] (some L)
  have he : MQ.freshContexts (JBIG2.SymbolDict.refineContextCount p) ++
      MQ.freshContexts (IntDecode.intContextsSize p.codeLen) =
      JBIG2.SymbolDict.freshContexts p := by
    have hz : JBIG2.SymbolDict.refineContextCount p = 0 := rfl
    simp only [JBIG2.SymbolDict.freshContexts, JBIG2.SymbolDict.contextsSize, hz, Nat.zero_add]
    change ByteArray.empty ++ _ = _
    simp
  unfold JBIG2.SymbolDict.decodeRegion at hr
  have hn : (#[] : Array Bitmap).size = 0 := rfl
  have hh : dictionaryHeader.flags.huff = false := rfl
  simp only [hh, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hn, hc] at hr
  unfold SymbolSegment.decodeArith
  simp only [bind, Except.bind, pure, Except.pure, hn, hc]
  rw [he, hr]
  exact ⟨_, _, rfl⟩

/-- From any reader with exactly the emitted bytes, recover the exported bitmap
and retain no contexts. This includes the header and the no-reference checks. -/
theorem dictionary_segment {src : Spec.Bitmap} {L : Limits} {r : Reader}
    (hf : src.WF) (hw : src.width < 2^32) (hh : src.height < unknownPageHeight)
    (hb : DictionaryBudget L src) (hd : Rd r (dictionaryData src)) :
    ∃ d, decodeSymbolSegment L r [] = .ok d ∧ d.toSpec = ⟨[src], none⟩ ∧
      d.bytes = Control.packedBytes src.width src.height := by
  obtain ⟨next, res, st, hp, hr, he⟩ := dictionary_region hf hw hh hb hd
  obtain ⟨gb, gr, ha⟩ := dictionary_arith (dictionary_checkDict hb.perDict hb.total _) hr
  let d : SymbolDictionary := ⟨res.exported, none⟩
  have hs : d.toSpec = ⟨[src], none⟩ := by
    exact congrArg (fun a : Spec.SymbolDict.Result =>
      (⟨a.exported, none⟩ : Spec.SymbolDictionary)) he
  refine ⟨d, ?_, hs, ?_⟩
  · unfold decodeSymbolSegment
    have hz : L.check .symbolsTotal (Referred.numSymbols []) .symbolDict next.pos = .ok () :=
      (Limits.check_ok_iff ..).mpr (Nat.zero_le _)
    have hh : dictionaryHeader.flags.huff = false := rfl
    have hc : dictionaryHeader.flags.ctxRetained = false := rfl
    have hstart : SymbolSegment.startContexts dictionaryHeader (Referred.dicts []) r.pos =
        .ok none := rfl
    have hin : Referred.symbols [] = #[] := rfl
    simp only [hp, bind, Except.bind, hh, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, hz, hstart, hin, ha, hc]
    rfl
  · rw [← d.toSpec_bytes, hs]
    simp [Spec.SymbolDictionary.bytes, Spec.Bitmap.bytes, Control.packedBytes, Bitmap.strideOf]

/-- The page and body guards suffice for both segment decoders. Work uses
the length of the complete dictionary data, including the fixed header. -/
theorem dictionary_source {p : Page} {L : Limits} {r : Reader}
    (hp : pageFits L p = true)
    (hc : 1 ≤ L.maxSymbolsPerDict) (ht : 1 ≤ L.maxSymbolsTotal)
    (hw : p.bitmap.width ≤ L.maxSymbolSide) (hh : p.bitmap.height ≤ L.maxSymbolSide)
    (ha : p.bitmap.width * p.bitmap.height ≤
      (L.forSegment (dictionaryData (sourceBitmap p)).length).maxWork)
    (hd : Rd r (dictionaryData (sourceBitmap p))) :
    let limits := L.forSegment (dictionaryData (sourceBitmap p)).length
    ∃ d, decodeSymbolSegment limits r [] = .ok d ∧
      d.toSpec = ⟨[sourceBitmap p], none⟩ ∧
      d.bytes = Control.packedBytes p.bitmap.width p.bitmap.height ∧
      Spec.decodeSymbolSegment limits r [] = .ok ⟨[sourceBitmap p], none⟩ := by
  have hb := dictionary_budget hp hc ht hw hh ha
  simp only [pageFits, decide_eq_true_eq] at hp
  obtain ⟨_, _, _, _, _, w, _, h, _⟩ := hp
  obtain ⟨d, hf, hs, hbytes⟩ := dictionary_segment
    (src := sourceBitmap p) (Spec.Bitmap.wf_ofFn _ _ _) w h hb hd
  refine ⟨d, hf, hs, hbytes, ?_⟩
  have he := Spec.decodeSymbolSegment_eq (L.forSegment (dictionaryData (sourceBitmap p)).length)
    r [] (by simp [Referred.tables])
  rw [hf] at he
  exact he.symm.trans (congrArg Except.ok hs)

end JBIG2.Encode.RoundTrip
