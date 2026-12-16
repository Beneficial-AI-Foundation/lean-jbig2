import JBIG2Spec.RoundTrip.Selection
import JBIG2Spec.Decode
import JBIG2Spec.RoundTrip.Dictionary
import JBIG2Spec.RoundTrip.Emission
import JBIG2Spec.RoundTrip.Shape
import JBIG2Spec.RoundTrip.TextSegment

/-!
# Walking the two symbol segments (Plan.md §§4 C12, 5.3, T.88 7.4.2–3 and 8.2)

Segment 1 stores a one-symbol dictionary alongside the initial page buffer.
Segment 2 consumes that dictionary, paints the page and releases the dictionary.
Each payload receives its own segment limits while the page keeps the limits
from its page information segment.
-/

namespace JBIG2.Encode.RoundTrip

open Spec.Control (State Stored payloads)

variable {L P : Limits} {p : Page} {inp : Input} {n t : Node}

private def symbolStart (P : Limits) (p : Page) : State :=
  ({} : State).openNew p.number 0 (initialPage P p)

private def symbolValue (p : Page) : Stored := .dict ⟨[sourceBitmap p], none⟩

private def withDictionary (P : Limits) (p : Page) : State :=
  { symbolStart P p with
    store := (∅ : Std.HashMap Nat (Nat × Stored)).insert 1 (p.number, symbolValue p)
    retained := (symbolValue p).bytes }

private theorem withDictionary_bound (P : Limits) (hp : pageFits L p = true)
    (g : SymbolGuards L p) :
    (withDictionary P p).retained + (withDictionary P p).buffered ≤ L.maxRetainedBytes := by
  have bytes : (symbolValue p).bytes = Control.packedBytes p.bitmap.width p.bitmap.height := by
    simp [symbolValue, Stored.bytes, Spec.SymbolDictionary.bytes, Spec.Bitmap.bytes,
      Control.packedBytes, Bitmap.strideOf]
  simp only [withDictionary, symbolStart, State.openNew, Nat.zero_add, bytes, initialPage_bytes P hp]
  exact g.retained

private theorem put_dictionary (P : Limits) (hp : pageFits L p = true)
    (g : SymbolGuards L p) (len off : Nat) :
    (symbolStart P p).put (L.forSegment len) 1 p.number (symbolValue p) true off =
      .ok (withDictionary P p) := by
  have check : (L.forSegment len).check .retainedBytes
      ((symbolStart P p).retained + (symbolValue p).bytes + (symbolStart P p).buffered)
      .page off = .ok () := by
    apply (Limits.check_ok_iff ..).mpr
    change 0 + (symbolValue p).bytes + (symbolStart P p).buffered ≤ L.maxRetainedBytes
    rw [Nat.zero_add]
    exact withDictionary_bound P hp g
  simp only [State.put, Bool.not_true, Bool.false_eq_true, ↓reduceIte, check, bind, Except.bind]
  simp [State.release, symbolStart, State.openNew, withDictionary, pure, Except.pure]

private theorem dictionary_step (P : Limits) (hp : pageFits L p = true)
    (g : SymbolGuards L p) (hd : Describes inp n.seg (dictionarySeg p))
    (ha : n.assoc = .page p.number) (hr : n.refs = []) :
    ∃ d : SymbolDictionary, d.toSpec = ⟨[sourceBitmap p], none⟩ ∧
      Spec.Control.step payloads L .strict inp (symbolStart P p) 1 n =
        .ok (.cont (withDictionary P p)) := by
  obtain ⟨r, read, rd⟩ := hd.dataReader
  obtain ⟨d, _, hs, _, dec⟩ := dictionary_source hp g.perDict g.total g.width g.height
    g.dictionaryWork rd
  refine ⟨d, hs, ?_⟩
  have kind : n.type = .symbolDict := by rw [Node.type, hd.header]; rfl
  have len : n.seg.dataLen = (dictionaryData (sourceBitmap p)).length := hd.dataLen
  have page : Control.pageOf n = p.number := by rw [Control.pageOf, ha]
  have keep : Control.keeps .strict n = true := by rw [Control.keeps, hd.header]; rfl
  have refs : Spec.Control.referredInputs (symbolStart P p) n = .ok [] := by
    rw [Spec.Control.referredInputs, Spec.Control.collectInputs, hr]
    rfl
  simp only [Spec.Control.step, read, kind, len, page, keep, refs, payloads, dec, bind, Except.bind]
  rw [show Stored.dict ⟨[sourceBitmap p], none⟩ = symbolValue p from rfl, put_dictionary P hp g]
  rfl

private theorem withDictionary_opened (P : Limits) (p : Page) :
    (withDictionary P p).opened.toList = [(p.number, ⟨p.number, 0, initialPage P p⟩)] :=
  openNew_singleton ..

private theorem text_inputs (P : Limits) (hd : Describes inp t.seg (textSeg p))
    (hr : t.refs = [1]) :
    Spec.Control.referredInputs (withDictionary P p) t =
      .ok [.dict ⟨[sourceBitmap p], none⟩] := by
  have refs : t.seg.header.referred = [1] := by rw [hd.header]; rfl
  have lookup : (withDictionary P p).stored? 1 = some (symbolValue p) := by
    simp [State.stored?, withDictionary]
  rw [Spec.Control.referredInputs, Spec.Control.collectInputs, hr, refs]
  simp only [List.zip_cons_cons, List.zip_nil_left, List.mapM_cons, lookup]
  rfl

private def afterText (P : Limits) (p : Page) : State :=
  (withDictionary P p).setPage p.number (paintedPage P p)

private theorem afterText_fields (P : Limits) (p : Page) :
    (afterText P p).buffered = Control.packedBytes p.bitmap.width p.bitmap.height ∧
    (afterText P p).decoded = 0 ∧ (afterText P p).pages = #[] ∧
    (afterText P p).store.toList = [(1, (p.number, symbolValue p))] ∧
    (afterText P p).retained = (symbolValue p).bytes := by
  rw [afterText, State.setPage, get_singleton (withDictionary_opened P p)]
  refine ⟨?_, rfl, rfl, toList_insert_empty .., rfl⟩
  simp only [withDictionary, symbolStart, State.openNew, Nat.zero_add, Nat.sub_self,
    paintedPage_bytes]

private theorem text_step (hp : pageFits L p = true) (hp' : pageFits P p = true)
    (hc : canPaint p = true) (g : SymbolGuards L p)
    (hd : Describes inp t.seg (textSeg p)) (ha : t.assoc = .page p.number)
    (hr : t.refs = [1]) {d : SymbolDictionary} (hs : d.toSpec = ⟨[sourceBitmap p], none⟩) :
    Spec.Control.step payloads L .strict inp (withDictionary P p) 2 t =
      .ok (.cont (afterText P p)) := by
  obtain ⟨r, read, rd⟩ := hd.dataReader
  obtain ⟨_, _, _, dec⟩ := text_source hp g.total g.instances hs rd
  have kind : t.type = .immediateLosslessText := by rw [Node.type, hd.header]; rfl
  have len : t.seg.dataLen = (textData (pageRegion p) (sourceBitmap p)).length := hd.dataLen
  have page : Control.pageOf t = p.number := by rw [Control.pageOf, ha]
  have opened : Spec.Control.openPage (withDictionary P p) t = .ok (initialPage P p) := by
    rw [Spec.Control.openPage, page, page_singleton (withDictionary_opened P p)]
  have update (n : Nat) : Spec.Control.updatePage (L.forSegment n)
      (withDictionary P p) t (paintedPage P p) t.seg.dataStart = .ok (afterText P p) := by
    rw [Spec.Control.updatePage, page]
    have check : (L.forSegment n).check .decodedBytes
        ((afterText P p).decoded + (afterText P p).buffered) .page t.seg.dataStart = .ok () := by
      rw [(afterText_fields P p).2.1, Nat.zero_add, (afterText_fields P p).1]
      apply (Limits.check_ok_iff ..).mpr
      have bytes := (pageFits_bytes hp).1
      exact bytes
    unfold afterText at check
    simp only [check]
    rfl
  have immediate : (SegmentType.immediateLosslessText == .intermediateText) = false := rfl
  simp only [Spec.Control.step, read, kind, len, opened, text_inputs P hd hr, payloads, dec,
    bind, Except.bind, immediate, Bool.false_eq_true, ↓reduceIte,
    initialPage_placeRegion hp' hc, update]
  rfl

private theorem release_text (P : Limits) (hd : Describes inp t.seg (textSeg p))
    (hr : t.refs = [1]) :
    Spec.Control.releaseReferred .strict (afterText P p) t = (afterText P p).release 1 := by
  rw [Spec.Control.releaseReferred, hr, hd.header]
  rfl

/-- Releasing the dictionary after the text region clears the retained-byte
charge and leaves the painted page as the only open buffer. -/
private theorem released_fields (P : Limits) (p : Page) :
    let st := (afterText P p).release 1
    st.opened.toList = [(p.number, ⟨p.number, 0, paintedPage P p⟩)] ∧
    st.buffered = Control.packedBytes p.bitmap.width p.bitmap.height ∧
    st.decoded = 0 ∧ st.pages = #[] ∧ st.store.toList = [] ∧ st.retained = 0 := by
  obtain ⟨hb, hd, he, hs, hr⟩ := afterText_fields P p
  rw [State.release, get_singleton hs]
  refine ⟨setPage_singleton (withDictionary_opened P p) _, hb, hd, he,
    toList_erase_singleton hs, ?_⟩
  exact hr ▸ Nat.sub_self _

/-- The strict specification walk processes the dictionary and text nodes in order.
The remaining nodes start at index 3 with a single full page buffer and no output yet. -/
theorem symbols_walk (rest : List Node) (hp : pageFits L p = true)
    (hc : canPaint p = true) (g : SymbolGuards L p)
    (hd : Describes inp n.seg (dictionarySeg p)) (ha : n.assoc = .page p.number)
    (hr : n.refs = []) (ht : Describes inp t.seg (textSeg p))
    (hta : t.assoc = .page p.number) (htr : t.refs = [1]) :
    let limits := L.forSegment (File.pageInfoData p.info).length
    ∃ st : State,
      Spec.Control.walk payloads L .strict inp (n :: t :: rest) 1
          (({} : State).openNew p.number 0 (initialPage limits p)) =
        Spec.Control.walk payloads L .strict inp rest 3 st ∧
      st.opened.toList = [(p.number, ⟨p.number, 0, paintedPage limits p⟩)] ∧
      st.buffered = Control.packedBytes p.bitmap.width p.bitmap.height ∧
      st.decoded = 0 ∧ st.pages = #[] ∧ st.retained = 0 := by
  intro limits
  obtain ⟨d, hs, dict⟩ := dictionary_step limits hp g hd ha hr
  have text := text_step hp (pageFits_forSegment hp (File.pageInfoData p.info).length)
    hc g ht hta htr hs
  obtain ⟨ho, hb, hd', he, _, hzero⟩ := released_fields limits p
  refine ⟨(afterText limits p).release 1, ?_, ho, hb, hd', he, hzero⟩
  have release : Spec.Control.releaseReferred .strict (withDictionary limits p) n =
      withDictionary limits p := by
    rw [Spec.Control.releaseReferred, hr]
    rfl
  unfold symbolStart at dict
  rw [walk_cont _ dict release (withDictionary_bound limits hp g)]
  refine walk_cont rest text (release_text limits ht htr) ?_
  rw [hzero, Nat.zero_add, hb]
  exact (pageFits_bytes hp).2

end JBIG2.Encode.RoundTrip
