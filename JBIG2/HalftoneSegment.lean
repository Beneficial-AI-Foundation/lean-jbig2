import JBIG2.PatternDict
import JBIG2.Halftone

/-!
# Pattern dictionary and halftone region segments (Plan.md §3, §5.2; T.88 7.4.4, 7.4.5; task 6.5)

The segment-level wrappers the control procedure (`JBIG2/Decode.lean`) calls:

* `decodePatternDictSegment L data` — a **pattern dictionary segment** (type 16, 7.4.4): the
  data header (7.4.4.1, `parsePatternDictHeader`, task 1.5), then the pattern dictionary
  decoding procedure (6.7.5) on the rest of the data (`PatternDict.decodeRegion`, task 6.2:
  HNUMPATS = GRAYMAX + 1 ≤ `maxPatterns` and the collective bitmap size checked first). The
  result, a `PatternDictionary`, keeps the header and the patterns HPATS (GRAYMAX + 1
  bitmaps of HDPW × HDPH, `JBIG2.Spec.HalftoneEquiv.patternDict_decodeRegion_dims`).
* `decodeHalftoneSegment L data pd` — a **halftone region segment** (types 20, 22, 23,
  7.4.5): the data header (7.4.5.1, `parseHalftoneHeader`), then the halftone region
  decoding procedure (6.6.5) against the patterns of the **one** referred pattern dictionary
  `pd` (7.4.5.2: HNUMPATS, HPATS, HPW, HPH are the dictionary's; `validate` requires exactly
  one reference, to a pattern dictionary). `Halftone.decodeRegion` takes HPW × HPH from the
  first pattern; patterns decoded by `decodePatternDictSegment` all have the header's size, so
  this is `Spec.Halftone.Params.ofHeader hd pd.header` (`Halftone.paramsOf_eq`). Returns the
  region information (its placement and external combination operator, 7.4.1) and HTREG.

Strictness is that of the procedures (`JBIG2/PatternDict.lean`, `JBIG2/Halftone.lean`): a
grey value > GRAYMAX is `malformed` (halftone, `b` = 3; jbig2dec clamps it), HDPW 129–255 is
accepted (jbig2dec rejects it), HMMR/HDMMR = 1 ignores the template bits (as the specs).

**Source caveat.** No text of T.88 has been read in this project (`docs/standard.md` §1).
This follows jbig2dec `jbig2_halftone.c` (`jbig2_pattern_dictionary`,
`jbig2_halftone_region`), SerenityOS `JBIG2Loader.cpp` (`decode_pattern_dictionary`,
`decode_halftone_region`) and hayro-jbig2 at the commits pinned in `docs/standard.md` §1.2,
read only, nothing copied.
-/

namespace JBIG2

/-- A decoded pattern dictionary (7.4.4): its data header and its patterns HPATS
(`GRAYMAX + 1` bitmaps of `HDPW × HDPH`). -/
structure PatternDictionary where
  /-- The pattern dictionary data header (7.4.4.1). -/
  header : PatternDictHeader
  /-- HPATS[0] … HPATS[GRAYMAX]. -/
  patterns : Array Bitmap

/-- The packed bytes of the patterns (for `Limits.maxRetainedBytes`). -/
def PatternDictionary.bytes (d : PatternDictionary) : Nat :=
  d.patterns.foldl (fun acc b => acc + b.data.size) 0

/-- **Decodes a pattern dictionary segment** (7.4.4; module doc) from its data `data`. -/
def decodePatternDictSegment (L : Limits) (data : Reader) : Except Error PatternDictionary := do
  let (hd, r) ← parsePatternDictHeader data
  let pats ← PatternDict.decodeRegion L hd r
  pure { header := hd, patterns := pats }

/-- **Decodes a halftone region segment** (7.4.5; module doc) from its data `data` and the
referred pattern dictionary `pd`: its region information and HTREG. -/
def decodeHalftoneSegment (L : Limits) (data : Reader) (pd : PatternDictionary) :
    Except Error (RegionInfo × Bitmap) := do
  let (hd, r) ← parseHalftoneHeader data
  let b ← Halftone.decodeRegion L hd pd.patterns r
  pure (hd.region, b)

end JBIG2
