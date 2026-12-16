import JBIG2Spec.C11
import JBIG2Spec.RoundTrip.Builder
import JBIG2Spec.RoundTrip.Ordered
import JBIG2Spec.RoundTrip.Validation
import JBIG2Spec.RoundTrip.Control

/-!
# C12: lossless page round trips (Plan §§4 and 5.3)

T.88 6.2, 6.4–5, 7.1–4, 8.2 and Annex D.1, D.3. The only premise in
each case is successful encoding. The public decoder runs with the same
limits and strict options. Embedded outputs are self-contained and already
in segment-number order, so D.3 ordering leaves their parsed records unchanged.

`Page.toSpec` observes the page number, original page information, default
pixel, raster dimensions and every visible pixel. Packed row padding is
outside this comparison. Mapping inside `Except` preserves failures, and
a sequential result must contain exactly one page.
-/

namespace JBIG2

open Encode Encode.RoundTrip

variable {L : Limits} {p : Page} {out : ByteArray} {pf : ParsedFile} {s : Structure}

private theorem file_from_structure
    (parse : parseFile L out = .ok pf)
    (valid : validate L pf DecodeOptions.strict.graph = .ok s)
    (walk : Spec.decodeStructure L .strict { main := out } s = .ok #[p.toSpec]) :
    (decodeFile L out .strict).map (Array.map Page.toSpec) = .ok #[p.toSpec] := by
  rw [c11_file]
  simp only [Spec.decodeFile, Spec.decodeFileWith, bind, Except.bind, parse, valid]
  exact walk

private theorem embedded_from_structure
    (parse : parseEmbedded L { main := out } = .ok pf)
    (ordered : pf.orderEmbedded = pf)
    (valid : validate L pf DecodeOptions.strict.graph = .ok s)
    (pages : pageNumbers s = [p.number])
    (walk : Spec.decodeStructure L { DecodeOptions.strict with pages := .only p.number }
      { main := out } s = .ok #[p.toSpec]) :
    (decodeEmbedded L none out .strict).map Page.toSpec = .ok p.toSpec := by
  rw [c11_embedded]
  unfold Spec.decodeStructure at walk
  simp only [Spec.decodeEmbedded, Spec.decodeEmbeddedWith, Option.getD_none, bind,
    Except.bind, parse, ordered, valid, embeddedPage_singleton pages, walk]
  rfl

/-- C12 for a sequential file containing one full-page generic region. -/
theorem c12_generic_file (h : encodeGeneric L .sequential p = some out) :
    (decodeFile L out .strict).map (Array.map Page.toSpec) = .ok #[p.toSpec] := by
  have enc := encodeGeneric_shape h
  obtain ⟨_, parse, desc⟩ := parseFile_encodeGeneric h
  obtain ⟨_, valid, nodes, pages⟩ := generic_validate DecodeOptions.strict.graph enc.fits desc
  exact file_from_structure parse valid (generic_structure enc.fits enc.paint desc nodes pages).1

/-- C12 for a generic PDF image stream with no globals. -/
theorem c12_generic_embedded (h : encodeGeneric L .embedded p = some out) :
    (decodeEmbedded L none out .strict).map Page.toSpec = .ok p.toSpec := by
  have enc := encodeGeneric_shape h
  obtain ⟨_, parse, desc⟩ := parseEmbedded_encodeGeneric h
  obtain ⟨_, valid, nodes, pages⟩ := generic_validate DecodeOptions.strict.graph enc.fits desc
  exact embedded_from_structure parse (generic_orderEmbedded desc) valid pages
    (generic_structure enc.fits enc.paint desc nodes pages).2

/-- C12 for a sequential file with a symbol dictionary and a text region. -/
theorem c12_symbols_file (h : encodeSymbols L .sequential p = some out) :
    (decodeFile L out .strict).map (Array.map Page.toSpec) = .ok #[p.toSpec] := by
  obtain ⟨enc, guards⟩ := encodeSymbols_shape h
  obtain ⟨_, parse, desc⟩ := parseFile_encodeSymbols h
  obtain ⟨_, valid, nodes, pages⟩ := symbols_validate DecodeOptions.strict.graph enc.fits desc
  exact file_from_structure parse valid
    (symbols_structure enc.fits enc.paint guards desc nodes pages).1

/-- C12 for a PDF image stream with a local dictionary and a text region. -/
theorem c12_symbols_embedded (h : encodeSymbols L .embedded p = some out) :
    (decodeEmbedded L none out .strict).map Page.toSpec = .ok p.toSpec := by
  obtain ⟨enc, guards⟩ := encodeSymbols_shape h
  obtain ⟨_, parse, desc⟩ := parseEmbedded_encodeSymbols h
  obtain ⟨_, valid, nodes, pages⟩ := symbols_validate DecodeOptions.strict.graph enc.fits desc
  exact embedded_from_structure parse (symbols_orderEmbedded desc) valid pages
    (symbols_structure enc.fits enc.paint guards desc nodes pages).2

end JBIG2
