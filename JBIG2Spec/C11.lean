import JBIG2Spec.Decode

/-!
# C11: agreement of the decoder and the specification

Plan.md §§4–5, T.88 (08/2018) 7.1, clause 8 and Annex D.
The control walk proves the code-table invariant needed by the dictionary
and text decoders. Their segment proofs therefore discharge the two remaining
payload obligations even on malformed input. Parsing, graph validation and
page selection are shared with the specification.

`Page.toSpec` preserves the page number, page information, default pixel and
all visible pixels. Mapping inside `Except` preserves the full error record.
-/

namespace JBIG2

/-- C11 for a structure and its input buffers. The pages agree in page-information
order, including those still open when the walk ends. -/
theorem c11_structure (L : Limits) (opt : DecodeOptions) (inp : Input) (s : Structure) :
    (decodeStructure L opt inp s).map (Array.map Page.toSpec) =
      Spec.decodeStructure L opt inp s :=
  Spec.decodeStructure_eq_of_sim Spec.Control.payloads_sim L opt inp s

/-- C11 for sequential and random-access files, for every byte array, set of
limits and choice of options. -/
theorem c11_file (L : Limits) (bytes : ByteArray) (opt : DecodeOptions) :
    (decodeFile L bytes opt).map (Array.map Page.toSpec) = Spec.decodeFile L bytes opt :=
  Spec.decodeFile_eq_of_sim Spec.Control.payloads_sim L bytes opt

/-- C11 for embedded images with or without globals. Errors retain the offset
within the buffer where the failure occurred. -/
theorem c11_embedded (L : Limits) (globals : Option ByteArray) (data : ByteArray)
    (opt : DecodeOptions) :
    (decodeEmbedded L globals data opt).map Page.toSpec = Spec.decodeEmbedded L globals data opt :=
  Spec.decodeEmbedded_eq_of_sim Spec.Control.payloads_sim L globals data opt

end JBIG2
