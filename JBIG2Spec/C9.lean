import JBIG2Spec.Diagnostic.DictArith
import JBIG2Spec.Diagnostic.DictHuff

/-!
# C9 for symbol dictionaries and text regions

Plan.md §§4–5, T.88 (08/2018) 6.4–6.5, 7.4.2–3 and Annexes A, B and E.
Each region agrees with the diagnostic specification on the full error or
result. Erasing diagnostics recovers the checked specification's observations.
For Huffman coding these include the unread bits. For arithmetic coding they
include all registers, the byte pointer, readable bytes and context lists.
The Huffman assumptions are the code certificates supplied by table selection.
-/

namespace JBIG2.Spec

open Diagnostic
open SymbolDictEquiv
open SymbolDictEquiv.HuffmanSource (TablesOK)
open TextEquiv (ERel)
open TextEquiv.Arithmetic (Layout)

/-- Arithmetic dictionary region with fresh contexts. Dispatch is checked at
the header boundary before the symbol-count and code-length checks. -/
def Diagnostic.DictArith.decodeRegion (L : Limits) (hdr : SymbolDictHeader)
    (inputs : List Bitmap) (r : Reader) :
    Except Error (SymbolDict.Result × SymbolDict.ArithState) := do
  if hdr.flags.huff then throw (Error.unsupported .symbolDict r.pos 0 2)
  SymbolSegment.checkDict L hdr inputs.length r.pos
  let sp := SymbolDict.Params.ofHeader hdr inputs
  DictArith.decode r.pos (some L) sp
    ⟨MQ.initdec (MQEquiv.segment r.data r.pos r.stop), IntCodeEquiv.IntCxs.fresh sp.codeLen,
      MQ.freshContexts (SymbolDict.genericContextCount sp),
      MQ.freshContexts (SymbolDict.refineContextCount sp)⟩

/-- Huffman dictionary region with the selected codes and fresh GR contexts.
The region interface returns the final reader along with the symbols. -/
def Diagnostic.DictHuff.decodeRegion (L : Limits) (hdr : SymbolDictHeader)
    (inputs : List Bitmap) (tb : SymbolDict.HuffTables) (r : Reader) :
    Except Error (SymbolDict.Result × BitReader) := do
  SymbolSegment.checkDict L hdr inputs.length r.pos
  let sp := SymbolDict.Params.ofHeader hdr inputs
  let (res, br, _) ← DictHuff.decode (some L) sp tb (BitReader.ofReader r .symbolDict)
    (MQ.freshContexts (SymbolDict.refineContextCount sp))
  pure (res, br)

private theorem dict_arith_sim (L : Limits) (hdr : SymbolDictHeader)
    (inputs : Array JBIG2.Bitmap) (r : Reader) :
    Rel (fun x y => x.1.toSpec = y.1 ∧ Arithmetic.ArithRel r.pos
      (JBIG2.SymbolDict.Params.ofHeader hdr inputs (some L)) x.2 y.2)
      (JBIG2.SymbolDict.decodeRegion L hdr inputs r)
      (DictArith.decodeRegion L hdr (inputs.toList.map JBIG2.Bitmap.toSpec) r) := by
  unfold JBIG2.SymbolDict.decodeRegion DictArith.decodeRegion
  rw [List.length_map, Array.length_toList, ← SymbolSegment.checkDict_eq]
  cases hdr.flags.huff with
  | true => exact Eq.refl _
  | false =>
    cases hc : JBIG2.SymbolDict.checkDict L hdr inputs.size r.pos with
    | error => exact Eq.refl _
    | ok u =>
      cases u
      -- Match the header and limit fields before unification unfolds the decoder.
      simpa only [Bool.false_eq_true, ↓reduceIte, bind, Except.bind,
        JBIG2.SymbolDict.Params.toSpec_ofHeader,
        show (JBIG2.SymbolDict.Params.ofHeader hdr inputs (some L)).limits = some L from rfl]
        using DictArith.decode_sim (p := JBIG2.SymbolDict.Params.ofHeader hdr inputs (some L))
          (checkDict_codeLen hc)
          (Arithmetic.fresh_rel (JBIG2.SymbolDict.Params.ofHeader hdr inputs (some L)) r)

private theorem dict_huff_eq (L : Limits) (hdr : SymbolDictHeader)
    (inputs : Array JBIG2.Bitmap) {tb : JBIG2.SymbolDict.HuffTables} (ht : TablesOK tb)
    (hm : HuffmanEquiv.WellCoded tb.bmSize.codes) (r : Reader) :
    (JBIG2.SymbolDict.decodeRegionHuffman L hdr inputs tb r).map (fun x => (x.1.toSpec, x.2)) =
      DictHuff.decodeRegion L hdr (inputs.toList.map JBIG2.Bitmap.toSpec) tb.toSpec r := by
  unfold JBIG2.SymbolDict.decodeRegionHuffman DictHuff.decodeRegion
  rw [List.length_map, Array.length_toList, ← SymbolSegment.checkDict_eq]
  cases JBIG2.SymbolDict.checkDict L hdr inputs.size r.pos with
  | error => rfl
  | ok u =>
    cases u
    let p := JBIG2.SymbolDict.Params.ofHeader hdr inputs (some L)
    have he := DictHuff.decode_sim p ht hm (BitReader.ofReader r .symbolDict)
      (MQEquiv.freshContexts_rel (JBIG2.SymbolDict.refineContextCount p))
    rw [show p.limits = some L from rfl, ← JBIG2.SymbolDict.refineContextCount_toSpec p,
      show p.toSpec = SymbolDict.Params.ofHeader hdr (inputs.toList.map JBIG2.Bitmap.toSpec)
        from rfl] at he
    simp only [bind, Except.bind]
    rw [← JBIG2.SymbolDict.refineContextCount_toSpec, JBIG2.SymbolDict.Params.toSpec_ofHeader]
    rcases Diagnostic.Dict.step he with ⟨e, x, y⟩ | ⟨⟨res, br, gr⟩, ⟨sr, sb, sg⟩, x, y, hr, hb, _⟩
    · rw [x, y]
      rfl
    · rw [x, y]
      exact congrArg Except.ok (Prod.ext hr hb)

namespace C9

/-- Arithmetic observations include every byte the coder can read, with
the marker extension past the end of the segment specified by Annex E. -/
def observe (st : Text.ArithState) :=
  (st.mq.C, st.mq.A, st.mq.CT, st.mq.pos, MQ.byteAt st.mq.data, st.ints, st.gr)

/-- The dictionary additionally exposes the generic contexts. -/
def observeDict (st : SymbolDict.ArithState) :=
  (observe ⟨st.mq, st.ints, st.gr⟩, st.gb)

private theorem slice_unique {cx : ByteArray} {off : Nat} {xs ys : MQ.Contexts}
    (hx : IntCodeEquiv.SliceRel cx off xs) (hy : IntCodeEquiv.SliceRel cx off ys)
    (hl : xs.length = ys.length) : xs = ys := by
  apply List.ext_getElem hl
  intro i hi hj
  have he := (hx.2 i hi).symm.trans (hy.2 i hj)
  simpa only [MQ.Contexts.get, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hj, Option.getD_some] using he

private theorem observe_eq {start base len : Nat} {d : JBIG2.MQ.Dec} {s t : Text.ArithState}
    (hs : Layout start base len d s) (ht : Layout start base len d t) :
    observe s = observe t := by
  have hx := hs.regs.sim
  have hy := ht.regs.sim
  have hi : s.ints.iax = t.ints.iax := funext fun u =>
    slice_unique (hs.iax u) (ht.iax u) ((hs.iaxLen u).trans (ht.iaxLen u).symm)
  have hd := slice_unique hs.iaid ht.iaid (hs.iaidLen.trans ht.iaidLen.symm)
  have h : s.ints = t.ints := by
    rw [← show IntCodeEquiv.IntCxs.mk s.ints.iax s.ints.iaid = s.ints from rfl, hi, hd]
  unfold observe
  rw [← hx.c, ← hy.c, ← hx.a, ← hy.a, ← hx.ct, ← hy.ct,
    Nat.add_left_cancel (hx.pos.symm.trans hy.pos),
    show MQ.byteAt s.mq.data = MQ.byteAt t.mq.data from
      funext fun j => (hx.data j).symm.trans (hy.data j),
    h, slice_unique hs.gr ht.gr (hs.grLen.trans ht.grLen.symm)]

private theorem observeDict_eq {start : Nat} {p : JBIG2.SymbolDict.Params}
    {d : JBIG2.SymbolDict.ArithState} {s t : SymbolDict.ArithState}
    (hs : Arithmetic.ArithRel start p d s) (ht : Arithmetic.ArithRel start p d t) :
    observeDict s = observeDict t :=
  Prod.ext (observe_eq hs.1 ht.1) (hs.2.cxOf_eq.symm.trans ht.2.cxOf_eq)

private theorem erase_arith {α β γ σ τ : Type} {f : α → β} {g : τ → γ}
    {R : σ → τ → Prop} {fast : Except Error (α × σ)} {diag : Except Error (β × τ)}
    {checked : Option (β × τ)}
    (h : Rel (fun x y => f x.1 = y.1 ∧ R x.2 y.2) fast diag)
    (hc : ERel (fun x y => f x.1 = y.1 ∧ R x.2 y.2) fast checked)
    (hu : ∀ {a b c}, R a b → R a c → g b = g c) :
    diag.toOption.map (fun x => (x.1, g x.2)) = checked.map (fun x => (x.1, g x.2)) := by
  rcases Diagnostic.Dict.step h with ⟨e, x, y⟩ | ⟨u, v, x, y, hv, hr⟩
  · rw [x] at hc
    rw [y]
    cases checked with
    | none => rfl
    | some => exact hc.elim
  · rw [x] at hc
    rw [y]
    cases checked with
    | none => exact hc.elim
    | some w =>
      exact congrArg some (Prod.ext (hv.symm.trans hc.1) (hu hr hc.2))

end C9

/-- C9 for arithmetic text, with arbitrary refinement flags, limits and ID
length. Both procedures agree on pixels and all arithmetic observations. -/
theorem c9_text_arithmetic (L : Limits) (hdr : TextRegionHeader)
    (symbols : Array JBIG2.Bitmap) (len : Nat) (r : Reader) :
    let fast := JBIG2.Text.decodeRegion L hdr symbols len r
    let diag := TextArith.decodeRegion L hdr (symbols.toList.map JBIG2.Bitmap.toSpec) len r
    let checked := TextEquiv.Arithmetic.checkedRegion L hdr symbols len r
    let R := Layout r.pos
      (JBIG2.Text.refineContextCount (JBIG2.Text.Params.ofHeader hdr symbols len (some L))) len
    Rel (fun x y => x.1.toSpec = y.1 ∧ R x.2 y.2) fast diag ∧
    ERel (fun x y => x.1.toSpec = y.1 ∧ R x.2 y.2) fast checked ∧
    diag.toOption.map (fun x => (x.1, C9.observe x.2)) =
      checked.map (fun x => (x.1, C9.observe x.2)) := by
  have he := TextArith.region_sim L hdr symbols len r
  have hc := TextEquiv.Arithmetic.c9_decodeRegion_checked L hdr symbols len r
  exact ⟨he, hc, C9.erase_arith (f := JBIG2.Bitmap.toSpec) he hc C9.observe_eq⟩

/-- C9 for arithmetic dictionaries, including single refinements, nested
aggregates, work limits and both bitmap context sets. -/
theorem c9_dictionary_arithmetic (L : Limits) (hdr : SymbolDictHeader)
    (inputs : Array JBIG2.Bitmap) (r : Reader) :
    let fast := JBIG2.SymbolDict.decodeRegion L hdr inputs r
    let syms := inputs.toList.map JBIG2.Bitmap.toSpec
    let diag := DictArith.decodeRegion L hdr syms r
    let checked := Region.decodeRegion L hdr syms (MQEquiv.segment r.data r.pos r.stop)
    let R := Arithmetic.ArithRel r.pos (JBIG2.SymbolDict.Params.ofHeader hdr inputs (some L))
    Rel (fun x y => x.1.toSpec = y.1 ∧ R x.2 y.2) fast diag ∧
    ERel (fun x y => x.1.toSpec = y.1 ∧ R x.2 y.2) fast checked ∧
    diag.toOption.map (fun x => (x.1, C9.observeDict x.2)) =
      checked.map (fun x => (x.1, C9.observeDict x.2)) := by
  have he := dict_arith_sim L hdr inputs r
  have hc := Region.c9_decodeRegion L hdr inputs r
  exact ⟨he, hc, C9.erase_arith (f := JBIG2.SymbolDict.Result.toSpec) he hc C9.observeDict_eq⟩

private theorem erase_huffman {α β : Type} {f : α → β} {fast : Except Error (α × BitReader)}
    {diag : Except Error (β × BitReader)} {checked : Option (β × List Bool)}
    (h : fast.map (fun x => (f x.1, x.2)) = diag)
    (hc : fast.toOption.map (fun x => (f x.1, x.2.remBits)) = checked) :
    diag.toOption.map (fun x => (x.1, x.2.remBits)) = checked := by
  rw [← h, ← hc]
  cases fast <;> rfl

/-- C9 for Huffman text with the selected tables. Diagnostics preserve the
full final reader, and its unread bits agree with the checked procedure. -/
theorem c9_text_huffman (L : Limits) (hdr : TextRegionHeader) (symbols : Array JBIG2.Bitmap)
    {tb : JBIG2.Text.HuffTables} (ht : TextEquiv.RefinedHuffTablesOK tb) (r : Reader) :
    let fast := JBIG2.Text.decodeRegionHuffman L hdr symbols tb r
    let diag := TextHuff.decodeRegion L hdr (symbols.toList.map JBIG2.Bitmap.toSpec) tb.toSpec r
    let checked := TextEquiv.checkedHuffmanRegion L hdr symbols tb.toSpec r
    fast.map (fun x => (x.1.toSpec, x.2)) = diag ∧
    diag.toOption.map (fun x => (x.1, x.2.remBits)) = checked := by
  have he := TextHuff.region_eq L hdr symbols ht r
  have hc := TextEquiv.c9_decodeRegionHuffman L hdr symbols ht r
  exact ⟨he, erase_huffman (f := JBIG2.Bitmap.toSpec) he hc⟩

/-- C9 for Huffman dictionaries with the selected tables, covering both
collective coding modes, single refinements and aggregates. -/
theorem c9_dictionary_huffman (L : Limits) (hdr : SymbolDictHeader)
    (inputs : Array JBIG2.Bitmap) {tb : JBIG2.SymbolDict.HuffTables} (ht : TablesOK tb)
    (hm : HuffmanEquiv.WellCoded tb.bmSize.codes) (r : Reader) :
    let fast := JBIG2.SymbolDict.decodeRegionHuffman L hdr inputs tb r
    let syms := inputs.toList.map JBIG2.Bitmap.toSpec
    let diag := DictHuff.decodeRegion L hdr syms tb.toSpec r
    let checked := Region.decodeRegionHuffman L hdr syms tb.toSpec
      (BitReader.ofReader r .symbolDict).remBits
    fast.map (fun x => (x.1.toSpec, x.2)) = diag ∧
    diag.toOption.map (fun x => (x.1, x.2.remBits)) = checked := by
  have he := dict_huff_eq L hdr inputs ht hm r
  have hc := Region.c9_decodeRegionHuffman L hdr inputs ht hm r
  exact ⟨he, erase_huffman (f := JBIG2.SymbolDict.Result.toSpec) he hc⟩

end JBIG2.Spec
