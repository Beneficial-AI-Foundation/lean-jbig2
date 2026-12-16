import JBIG2Spec.Decode.Pipeline
import JBIG2Spec.Decode.Symbols
import JBIG2Spec.Decode.Text

/-!
# Specification entry points for JBIG2 decoding

Plan.md §§4–5 (C11), T.88 (08/2018) 7.1, 7.4.2–3, clause 8 and Annex D.
The file and embedded entry points share structural parsing and validation
with the implementation. Segment payloads operate on specification bitmaps,
assigned codes and context lists. The control walk supplies the code validity
premises of the two segment proofs from the retained-table invariant.
-/

namespace JBIG2.Spec

/-- Decode symbol dictionaries and text regions from specification references. -/
def Control.payloads : Control.Payloads where
  symbolDict := decodeSymbolSegment
  text := decodeTextSegment

/-- The two segment decoders meet the control walk's payload obligations,
including exact errors and retained contexts. -/
theorem Control.payloads_sim : JBIG2.Control.PayloadsSim payloads where
  symbolDict := decodeSymbolSegment_eq
  text := decodeTextSegment_eq

/-- Decode a validated structure and return pages in page-information order. -/
def decodeStructure (L : Limits) (opt : DecodeOptions) (inp : Input) (s : Structure) :
    Except Error (Array Page) :=
  decodeStructureWith Control.payloads L opt inp s

/-- Decode a sequential or random-access file with the requested page selection. -/
def decodeFile (L : Limits) (bytes : ByteArray) (opt : DecodeOptions := {}) :
    Except Error (Array Page) :=
  decodeFileWith Control.payloads L bytes opt

/-- Decode an embedded image with optional globals, returning its selected page. -/
def decodeEmbedded (L : Limits) (globals : Option ByteArray) (data : ByteArray)
    (opt : DecodeOptions := {}) : Except Error Page :=
  decodeEmbeddedWith Control.payloads L globals data opt

/-- Specialize the structure pipeline to the specification's payload interface. -/
theorem decodeStructure_eq_of_sim (h : JBIG2.Control.PayloadsSim Control.payloads)
    (L : Limits) (opt : DecodeOptions) (inp : Input) (s : Structure) :
    (JBIG2.decodeStructure L opt inp s).map (Array.map JBIG2.Page.toSpec) =
      decodeStructure L opt inp s :=
  c11_structure_of_payloads h L opt inp s

/-- File pipeline agreement preserves page metadata, visible pixels and every
diagnostic field for all limits and options. -/
theorem decodeFile_eq_of_sim (h : JBIG2.Control.PayloadsSim Control.payloads)
    (L : Limits) (bytes : ByteArray) (opt : DecodeOptions) :
    (JBIG2.decodeFile L bytes opt).map (Array.map JBIG2.Page.toSpec) = decodeFile L bytes opt :=
  c11_file_of_payloads h L bytes opt

/-- Embedded pipeline agreement includes errors in either input buffer and
all page-selection outcomes. -/
theorem decodeEmbedded_eq_of_sim (h : JBIG2.Control.PayloadsSim Control.payloads)
    (L : Limits) (globals : Option ByteArray) (data : ByteArray) (opt : DecodeOptions) :
    (JBIG2.decodeEmbedded L globals data opt).map JBIG2.Page.toSpec =
      decodeEmbedded L globals data opt :=
  c11_embedded_of_payloads h L globals data opt

end JBIG2.Spec
