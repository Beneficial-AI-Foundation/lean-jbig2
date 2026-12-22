import JBIG2.Decode

/-!
# Conservative lenient decoding (Plan.md §§4, 7, task 11.3, T.88 6.1, 7.1, Annex D)

Enabling every tolerance up front can keep a released dictionary alive
and exhaust a retained-byte limit that strict decoding meets. Give strict
decoding priority. On failure retry once with the existing lenient preset,
preserving the selection and every limit. Each attempt uses fresh state.
A failed retry returns the retry's error. Neither path changes the grammar
for one-instance refinements or returns a partially decoded page.
-/

namespace JBIG2

/-- Decode a sequential or random-access file. Return every strict success
unchanged, using the tolerant decoder only after an error. -/
def decodeFileLenient (L : Limits) (bytes : ByteArray) (pages : PageSelection := .all) :
    Except Error (Array Page) :=
  match decodeFile L bytes { DecodeOptions.strict with pages } with
  | .ok ps => .ok ps
  | .error _ => decodeFile L bytes { DecodeOptions.lenient with pages }

/-- Decode an embedded image with optional globals. The retry uses the same
buffers and selection. With multiple pages, only an implicit selection allows
the retry to choose the first page. -/
def decodeEmbeddedLenient (L : Limits) (globals : Option ByteArray) (data : ByteArray)
    (pages : PageSelection := .all) : Except Error Page :=
  match decodeEmbedded L globals data { DecodeOptions.strict with pages } with
  | .ok p => .ok p
  | .error _ => decodeEmbedded L globals data { DecodeOptions.lenient with pages }

end JBIG2
