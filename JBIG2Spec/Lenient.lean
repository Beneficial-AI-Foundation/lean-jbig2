import JBIG2.Lenient
import JBIG2Spec.C11

/-!
# Conservativity of lenient decoding (Plan.md §§4, 7, task 11.3, T.88 6.1, 7.1, Annex D)

Strict successes preserve the entire returned value, including packed bytes
and metadata. The fallback equations keep the exact result of the retry.
The C11 statements express both policies in terms of the specification.
-/

namespace JBIG2

/-- Every file that strict decoding accepts returns the same pages in lenient mode. -/
theorem decodeFileLenient_of_ok {L : Limits} {bytes : ByteArray} {pages : PageSelection}
    {ps : Array Page} (h : decodeFile L bytes { DecodeOptions.strict with pages } = .ok ps) :
    decodeFileLenient L bytes pages = .ok ps := by
  rw [decodeFileLenient, h]

/-- A file rejected by strict decoding gets exactly the raw preset's result. -/
theorem decodeFileLenient_of_error {L : Limits} {bytes : ByteArray} {pages : PageSelection}
    {e : Error} (h : decodeFile L bytes { DecodeOptions.strict with pages } = .error e) :
    decodeFileLenient L bytes pages = decodeFile L bytes { DecodeOptions.lenient with pages } := by
  rw [decodeFileLenient, h]

/-- Strict success for an embedded image preserves the page for any globals buffer. -/
theorem decodeEmbeddedLenient_of_ok {L : Limits} {globals : Option ByteArray}
    {data : ByteArray} {pages : PageSelection} {p : Page}
    (h : decodeEmbedded L globals data { DecodeOptions.strict with pages } = .ok p) :
    decodeEmbeddedLenient L globals data pages = .ok p := by
  rw [decodeEmbeddedLenient, h]

/-- On strict failure the retry preserves the globals, input, limits and selection. -/
theorem decodeEmbeddedLenient_of_error {L : Limits} {globals : Option ByteArray}
    {data : ByteArray} {pages : PageSelection} {e : Error}
    (h : decodeEmbedded L globals data { DecodeOptions.strict with pages } = .error e) :
    decodeEmbeddedLenient L globals data pages =
      decodeEmbedded L globals data { DecodeOptions.lenient with pages } := by
  rw [decodeEmbeddedLenient, h]

/-- C11 for conservative lenient file decoding, including exact fallback errors. -/
theorem c11_file_lenient (L : Limits) (bytes : ByteArray) (pages : PageSelection) :
    (decodeFileLenient L bytes pages).map (Array.map Page.toSpec) =
      match Spec.decodeFile L bytes { DecodeOptions.strict with pages } with
      | .ok ps => .ok ps
      | .error _ => Spec.decodeFile L bytes { DecodeOptions.lenient with pages } := by
  rw [decodeFileLenient, ← c11_file, ← c11_file]
  cases decodeFile L bytes { DecodeOptions.strict with pages } <;> rfl

/-- C11 for conservative lenient embedded decoding with optional globals. -/
theorem c11_embedded_lenient (L : Limits) (globals : Option ByteArray) (data : ByteArray)
    (pages : PageSelection) :
    (decodeEmbeddedLenient L globals data pages).map Page.toSpec =
      match Spec.decodeEmbedded L globals data { DecodeOptions.strict with pages } with
      | .ok p => .ok p
      | .error _ => Spec.decodeEmbedded L globals data { DecodeOptions.lenient with pages } := by
  rw [decodeEmbeddedLenient, ← c11_embedded, ← c11_embedded]
  cases decodeEmbedded L globals data { DecodeOptions.strict with pages } <;> rfl

end JBIG2
