import JBIG2Spec.RoundTrip.Payload
import JBIG2Spec.RoundTrip.Text
import JBIG2Spec.Decode.Text
import JBIG2Spec.SegmentDataRoundTrip

/-!
# C12: the complete text segment of a one-symbol page

Plan.md §§4–5, T.88 (08/2018) 6.4 and 7.4.3.
The exported dictionary contains precisely the source bitmap. The header
round trip locates the coded data in the original buffer. C9 then lifts
the one-instance arithmetic round trip to both segment decoders, with
the page and symbol-body checks supplying the required limits.
-/

namespace JBIG2.Encode.RoundTrip

/-- All fields added by the one-instance text header fit their encoding. -/
theorem textHeader_wf {ri : RegionInfo} (h : RegionInfoWF ri) :
    TextRegionHeaderWF (textHeader ri) := by
  refine ⟨h, ?_, rfl, ⟨rfl, ?_⟩, ?_⟩
  · dsimp only [textHeader, TextFlags.WF]
    decide
  · simp [textHeader]
  · exact Nat.lt_of_succ_le (by decide : 2 ≤ 4294967296)

private theorem text_checks {ri : RegionInfo} {L : Limits}
    (hs : checkBitmapSize L ri.width ri.height .text = .ok ())
    (ht : 1 ≤ L.maxSymbolsTotal) (hi : 1 ≤ L.maxTextInstances) (off : Nat) :
    JBIG2.Text.checkRegion L (textHeader ri) 1 off = .ok () := by
  have hb : checkBitmapSize L ri.width ri.height .text off = .ok () :=
    (checkBitmapSize_ok_iff ..).mpr ((checkBitmapSize_ok_iff ..).mp hs)
  have he : L.check .textInstances 1 .text off = .ok () := (Limits.check_ok_iff ..).mpr hi
  have hn : L.check .symbolsTotal 1 .text off = .ok () := (Limits.check_ok_iff ..).mpr ht
  simp only [JBIG2.Text.checkRegion, textHeader, bind, Except.bind, hb, he, hn]

/-- The arithmetic region uses symbol zero and a zero-bit ID, and returns
the symbol unchanged after all size and count guards. -/
theorem text_region {ri : RegionInfo} {src : Spec.Bitmap} {L : Limits} {r : Reader}
    {syms : Array Bitmap} (hsym : syms.toList.map Bitmap.toSpec = [src])
    (hw : src.width = ri.width) (hh : src.height = ri.height)
    (hs : checkBitmapSize L ri.width ri.height .text = .ok ())
    (ht : 1 ≤ L.maxSymbolsTotal) (hi : 1 ≤ L.maxTextInstances)
    (hd : Rd r (textPayload ri src)) :
    ∃ bm st, JBIG2.Text.decodeRegion L (textHeader ri) syms 0 r = .ok (bm, st) ∧
      bm.toSpec = src := by
  have hf : src.WF := by
    obtain ⟨bm, _, he⟩ := List.mem_map.mp (hsym.symm ▸ List.mem_singleton_self src)
    exact he ▸ bm.toSpec_wf
  have hn : syms.size = 1 := by
    simpa using congrArg List.length hsym
  have hc := text_checks (ri := ri) hs ht hi r.pos
  rw [← hn] at hc
  have hl : JBIG2.Text.checkCodeLen L 0 r.pos = .ok () :=
    (JBIG2.Text.checkCodeLen_ok_iff ..).mpr ⟨Nat.zero_le _, .inl rfl⟩
  have he := textPayload_roundTrip (ri := ri) hf hw hh
  rw [← segment_of_rd hd] at he
  obtain ⟨bm, st, hfast⟩ := Spec.TextEquiv.c9_decodeRegion_complete L (textHeader ri)
    syms 0 r rfl rfl hc hl (by rw [hsym, he]; rfl)
  have hspec := Spec.TextEquiv.c9_decodeRegion L (textHeader ri) syms 0 r rfl hfast
  rw [hsym, he] at hspec
  exact ⟨bm, st, hfast, Option.some.inj hspec.symm⟩

/-- A reader spanning precisely the complete text segment recovers its region
information and the bitmap of the single referred dictionary. -/
theorem text_segment {ri : RegionInfo} {src : Spec.Bitmap} {L : Limits} {r : Reader}
    {d : SymbolDictionary} (hdict : d.toSpec = ⟨[src], none⟩)
    (hri : RegionInfoWF ri) (hw : src.width = ri.width) (hh : src.height = ri.height)
    (hs : checkBitmapSize L ri.width ri.height .text = .ok ())
    (ht : 1 ≤ L.maxSymbolsTotal) (hi : 1 ≤ L.maxTextInstances)
    (hd : Rd r (textData ri src)) :
    ∃ bm, decodeTextSegment L r [.dict d] = .ok (ri, bm) ∧ bm.toSpec = src ∧
      Spec.decodeTextSegment L r [.dict ⟨[src], none⟩] = .ok (ri, src) := by
  rw [textData_eq] at hd
  obtain ⟨next, hp, hn⟩ := Spec.SegmentDataRoundTrip.rd_textRegionHeader (textHeader_wf hri) hd
  have hrefs : [Referred.dict d].map Referred.toSpec = [.dict ⟨[src], none⟩] := by
    simp only [List.map_cons, List.map_nil, Referred.toSpec, hdict]
  have hnum : Referred.numSymbols [.dict d] = 1 := by
    rw [← Referred.toSpec_numSymbols, hrefs]
    rfl
  have hsym : (Referred.symbols [.dict d]).toList.map Bitmap.toSpec = [src] := by
    rw [← Referred.toSpec_symbols, hrefs]
    rfl
  obtain ⟨bm, _, hfast, he⟩ := text_region hsym hw hh hs ht hi hn
  have hf : decodeTextSegment L r [.dict d] = .ok (ri, bm) := by
    have hc : L.check .symbolsTotal 1 .text next.pos = .ok () := (Limits.check_ok_iff ..).mpr ht
    have hhuff : (textHeader ri).huffFlags = none := rfl
    have hz : Spec.SymbolDict.ceilLog2 1 = 0 := rfl
    simp only [decodeTextSegment, bind, Except.bind, hp, hnum, hc, hhuff, hz, hfast]
    rfl
  refine ⟨bm, hf, he, ?_⟩
  have hspec := Spec.decodeTextSegment_eq L r [.dict d] (by simp [Referred.tables])
  rw [hf, hrefs] at hspec
  exact hspec.symm.trans (congrArg (fun b => Except.ok (ri, b)) he)

/-- The page encoder's guards supply every limit for this segment. Its
one instance is unrefined, so it incurs no dictionary work charge. -/
theorem text_source {p : Page} {L : Limits} {r : Reader} {d : SymbolDictionary}
    (hp : pageFits L p = true) (ht : 1 ≤ L.maxSymbolsTotal) (hi : 1 ≤ L.maxTextInstances)
    (hdict : d.toSpec = ⟨[sourceBitmap p], none⟩)
    (hd : Rd r (textData (pageRegion p) (sourceBitmap p))) :
    let limits := L.forSegment (textData (pageRegion p) (sourceBitmap p)).length
    ∃ bm, decodeTextSegment limits r [.dict d] = .ok (pageRegion p, bm) ∧
      bm.toSpec = sourceBitmap p ∧
      Spec.decodeTextSegment limits r [.dict ⟨[sourceBitmap p], none⟩] =
        .ok (pageRegion p, sourceBitmap p) := by
  intro limits
  simp only [pageFits, decide_eq_true_eq] at hp
  obtain ⟨_, _, _, _, _, hw, _, hh, _, _, _, _, _, _, _, w, h, area, _⟩ := hp
  have hri : RegionInfoWF (pageRegion p) :=
    ⟨hw, Nat.lt_trans hh (by decide), Nat.zero_lt_succ _, Nat.zero_lt_succ _⟩
  exact text_segment (L := limits) hdict hri rfl rfl
    ((checkBitmapSize_ok_iff ..).mpr ⟨w, h, area⟩) ht hi hd

end JBIG2.Encode.RoundTrip
