import JBIG2.Huffman
import JBIG2Encode.Segment
import JBIG2Encode.SegmentData
import JBIG2Encode.Generic
import JBIG2Encode.Refine
import JBIG2Encode.Mmr

/-!
# Reference file writer: segments and the sequential organisation

Plan.md §5.3 (reference encoder: tests and proofs only), §8 (generated streams); T.88 7.2
(segment header), 7.2.7 (unknown data length), 7.4.6 (generic region), 7.4.7 (generic
refinement region), 7.4.8–7.4.11 (page information, end of page / stripe / file), 7.4.13
and B.2 (code tables), Annex D.1/D.2/D.4 (file organisations, file header); task 4.8.

A small writer on top of the round-tripped serialisers of task 1.7 (`serialiseHeader`,
`serialiseFileHeader`, `serialisePageInfo`, `serRegionInfo`, `serGenericRegionHeader`,
`serRefineRegionHeader`, `serCodeTableHeader`) and the reference encoders (MQ generic
regions `Encode.Generic`, MMR `Encode.Mmr`, refinement `Encode.Refine`):

* **Segment headers** (`mkHeader`): short form for at most 4 referred-to segments, long
  form beyond; retention bits padded to the length the form requires (`retentionBits`);
  a 4-byte page association field only for pages ≥ 256 (7.2.6); the data length of the data
  written, or unknown (`0xFFFFFFFF`) on request.
* **Numbering** (`Builder`): segments are numbered 0, 1, 2, … in the order they are added;
  `Builder.add` returns the number, which later segments name in their referred-to list.
* **Segment data**: page information (`pageInfoData`); generic regions (`genericData`:
  header + MQ data from `Encode.Generic.encodeBytes`, or MMR data from
  `Encode.Mmr.encodeBytes` without EOFB; with `unknownLength` the region height field is
  `0xFFFFFFFF` and the data ends with the end marker — `FF AC` from the MQ flush, `00 00`
  appended for MMR — and the 32-bit row count, 7.2.7); refinement regions (`refineData`:
  header + `Encode.Refine.encodeBytes` against the given reference and offsets); code
  tables (`UserTable.data`: header + the B.2 lines, `serUserLines`); end of stripe; end of
  page and end of file (empty).
* **Files** (`sequentialFile`, `randomAccessFile`, `Builder.file`): the file header (D.4)
  followed by header + data per segment (D.1), or all headers then all data parts (D.2).

## Code tables (B.2), the mirror of `JBIG2.Huffman.parseUserLines`

`serUserLines hd normals pl pu po` writes, MSB first: for each normal line `PREFLEN` in
HTPS bits and `RANGELEN` in HTRS bits (`RANGELOW` is implicit: the first is HTLOW, each
next one the previous plus `2^RANGELEN`); then the lower range line's `PREFLEN`, the upper
range line's `PREFLEN` and, when HTOOB, the OOB line's `PREFLEN`, each in HTPS bits. The
parser reads normal lines while `CURRANGELOW < HTHIGH`, so a `UserTable` parses back to
`toTable` exactly when its normal lines form that chain: every line but the last starts
below HTHIGH and the last one reaches it (`UserTable.chainOk`), and every field fits its
width (`UserTable.fieldsOk`). `UserTable.toTable` is literally the parser's
`JBIG2.Huffman.userTable` of the header and the chained normal lines.

## Caveats

* `unknownLength` with MMR: `parseFile` measures the data by the **first** `00 00` after
  the AT bytes (7.2.7), and MMR data may contain `00 00` before its end; the caller must
  check (the generated-streams suite uses unknown lengths with MQ only, whose data never
  holds `FF AC` before the flush marker).
* Nothing here checks well-formedness: the writer writes what it is given (a malformed
  record yields a malformed stream, as a test may want).
-/

namespace JBIG2.Encode.File

open JBIG2

/-! ## Segment headers and numbering -/

/-- A segment ready to be written: its header and its data part. -/
structure Seg where
  /-- The segment header (7.2). -/
  header : SegmentHeader
  /-- The data part. -/
  data : List UInt8
  deriving Repr, Inhabited

/-- The retention bits of a header (7.2.4): this segment's bit, one bit per referred-to
segment, then zeros up to 5 bits (short form) or a whole number of bytes (long form). -/
def retentionBits (longForm : Bool) (self : Bool) (refs : List Bool) : List Bool :=
  let bits := self :: refs
  let n := if longForm then 8 * ((refs.length + 8) / 8) else 5
  bits ++ List.replicate (n - bits.length) false

/-- A segment header: number, type, page (0 = global), referred-to segments with their
retention bits (`retainRefs`, padded with `false` / cut to the number of references),
this segment's retention bit, and the data length (`none` = unknown, 7.2.7). Short form
for at most 4 references; 4-byte page association for pages ≥ 256. -/
def mkHeader (number : Nat) (type : SegmentType) (page : Nat) (refs : List Nat)
    (retainSelf : Bool) (retainRefs : List Bool) (dataLength : Option Nat) : SegmentHeader :=
  let longForm := decide (4 < refs.length)
  let rr := (retainRefs ++ List.replicate refs.length false).take refs.length
  { number, type, deferredNonRetain := false, pageAssocLong := decide (256 ≤ page), longForm,
    retention := retentionBits longForm retainSelf rr, referred := refs, page, dataLength }

/-- The bytes of a segment in the sequential organisation: header, then data. -/
def Seg.bytes (s : Seg) : List UInt8 := serialiseHeader s.header ++ s.data

/-- A file under construction: the next segment number and the segments so far. -/
structure Builder where
  /-- The number of the next segment. -/
  next : Nat := 0
  /-- The segments, in order. -/
  segs : Array Seg := #[]
  deriving Inhabited

/-- Appends a segment numbered `b.next` and returns its number. `unknownLength` writes the
data length `0xFFFFFFFF` (only for an immediate generic region whose `data` ends with the
end marker and row count, `genericData … (unknownLength := true)`). -/
def Builder.add (b : Builder) (type : SegmentType) (page : Nat) (data : List UInt8)
    (refs : List Nat := []) (retainSelf : Bool := false) (retainRefs : List Bool := [])
    (unknownLength : Bool := false) : Nat × Builder :=
  let h := mkHeader b.next type page refs retainSelf retainRefs
    (if unknownLength then none else some data.length)
  (b.next, { next := b.next + 1, segs := b.segs.push { header := h, data } })

/-! ## Files (Annex D) -/

/-- A sequential file (D.1): the file header, then each segment's header and data. -/
def sequentialFile (fh : FileHeader) (segs : List Seg) : List UInt8 :=
  serialiseFileHeader fh ++ (segs.map Seg.bytes).flatten

/-- A random-access file (D.2): the file header, all segment headers, then all data parts
in the same order. -/
def randomAccessFile (fh : FileHeader) (segs : List Seg) : List UInt8 :=
  serialiseFileHeader fh ++ (segs.map fun s => serialiseHeader s.header).flatten ++
    (segs.map (·.data)).flatten

/-- The file of a builder: a sequential file (or random access when `random`) with the
given known page count; `extTemplates` sets the file header's flag bit 2 (Amd 2). -/
def Builder.file (b : Builder) (pages : Nat) (random : Bool := false)
    (extTemplates : Bool := false) : ByteArray :=
  let fh : FileHeader :=
    { organisation := if random then .randomAccess else .sequential, extTemplates,
      pageCount := some pages }
  pack (if random then randomAccessFile fh b.segs.toList else sequentialFile fh b.segs.toList)

/-! ## Segment data -/

/-- Page information data (7.4.8). -/
def pageInfoData (pi : PageInfo) : List UInt8 := serialisePageInfo pi

/-- End of stripe data (7.4.10): the end row. -/
def endOfStripeData (row : Nat) : List UInt8 := serialiseEndOfStripe { endRow := row }

/-- The parameters of the MQ generic decoding procedure for a generic region header (as
`JBIG2.Generic.Params.ofHeader`, without SKIP). -/
def genericParams (hd : GenericRegionHeader) : Spec.Generic.Params :=
  { width := hd.region.width, height := hd.region.height, gbTemplate := hd.flags.template,
    ext := hd.flags.ext, tpgdon := hd.flags.tpgdon, atPixels := hd.atPixels }

/-- The coded data of a generic region: MMR without EOFB (`Encode.Mmr.encodeBytes`) when
the header says MMR, else the MQ data of `Encode.Generic.encodeBytes` (ending with
`FF AC`). -/
def genericCoded (hd : GenericRegionHeader) (b : Spec.Bitmap) : List UInt8 :=
  if hd.flags.mmr then Mmr.encodeBytes b false else Generic.encodeBytes (genericParams hd) b

/-- Generic region segment data (7.4.6) coding `b` (whose size must be the header's).
With `unknownLength` (7.2.7) the region height field is `0xFFFFFFFF` and the data ends with
the end marker (`FF AC` already closes MQ data; `00 00` is appended for MMR) and the row
count `b.height`. -/
def genericData (hd : GenericRegionHeader) (b : Spec.Bitmap) (unknownLength : Bool := false) :
    List UInt8 :=
  let coded := genericCoded hd b
  if unknownLength then
    serGenericRegionHeader { hd with region := { hd.region with height := 0xFFFFFFFF } } ++
      coded ++ (if hd.flags.mmr then [0, 0] else []) ++ be32 b.height
  else serGenericRegionHeader hd ++ coded

/-- The parameters of the refinement decoding procedure for a refinement region header,
its reference and the reference offsets (as `JBIG2.Refine.Params.ofHeader`). -/
def refineParams (hd : RefineRegionHeader) (reference : Spec.Bitmap) (dx dy : Int) :
    Spec.Refine.Params :=
  { width := hd.region.width, height := hd.region.height, grTemplate := hd.flags.template,
    reference, refDX := dx, refDY := dy, tpgron := hd.flags.tpgron, atPixels := hd.atPixels }

/-- Generic refinement region segment data (7.4.7) coding `b` against `reference` with
offsets `dx`, `dy` (the control procedure uses 0, 0: 7.4.7.4). -/
def refineData (hd : RefineRegionHeader) (reference : Spec.Bitmap) (b : Spec.Bitmap)
    (dx dy : Int := 0) : List UInt8 :=
  serRefineRegionHeader hd ++ Refine.encodeBytes (refineParams hd reference dx dy) b

/-! ## Code tables (7.4.13, B.2) -/

/-- The B.2 table lines as bits (module doc): per normal line `PREFLEN` (HTPS bits) and
`RANGELEN` (HTRS bits), then the lower, upper and (when HTOOB) OOB `PREFLEN`s. The mirror of
`JBIG2.Huffman.parseUserLines`. -/
def serUserLines (hd : CodeTableHeader) (normals : List Spec.Huffman.Line) (pl pu po : Nat) :
    List Bool :=
  (normals.map fun l =>
      Spec.Huffman.codeBits hd.prefixSize l.prefLen ++
        Spec.Huffman.codeBits hd.rangeSize l.rangeLen).flatten ++
    Spec.Huffman.codeBits hd.prefixSize pl ++ Spec.Huffman.codeBits hd.prefixSize pu ++
    (if hd.oob then Spec.Huffman.codeBits hd.prefixSize po else [])

/-- Code table segment data: the 9-byte header and the lines packed MSB first, the last
byte padded with zeros. -/
def serCodeTable (hd : CodeTableHeader) (normals : List Spec.Huffman.Line) (pl pu po : Nat) :
    List UInt8 :=
  serCodeTableHeader hd ++ Mmr.packBits (serUserLines hd normals pl pu po)

/-- The normal lines of a B.2 table from their `(PREFLEN, RANGELEN)` pairs, chained from
`low`: each `RANGELOW` is the previous one plus `2^RANGELEN`. -/
def chainLines (low : Int) : List (Nat × Nat) → List Spec.Huffman.Line
  | [] => []
  | (p, r) :: rest => ⟨p, r, low, .normal⟩ :: chainLines (low + 2 ^ r) rest

/-- A user code table as a code table segment describes it (B.2): the header (HTOOB,
HTPS, HTRS, HTLOW, HTHIGH), the normal lines' `(PREFLEN, RANGELEN)` and the `PREFLEN`s of
the lower, upper and OOB lines (`oobPref` ignored without HTOOB). -/
structure UserTable where
  /-- The code table header (B.2.1–B.2.3). -/
  header : CodeTableHeader
  /-- `(PREFLEN, RANGELEN)` of the normal lines, in order. -/
  lines : List (Nat × Nat)
  /-- `PREFLEN` of the lower range line. -/
  lowerPref : Nat
  /-- `PREFLEN` of the upper range line. -/
  upperPref : Nat
  /-- `PREFLEN` of the OOB line (used when HTOOB). -/
  oobPref : Nat := 0
  deriving Repr, Inhabited

namespace UserTable

/-- The normal lines, chained from HTLOW. -/
def normals (u : UserTable) : List Spec.Huffman.Line := chainLines u.header.low u.lines

/-- The table the B.2 parser returns for this segment: `JBIG2.Huffman.userTable`. -/
def toTable (u : UserTable) : Spec.Huffman.Table :=
  JBIG2.Huffman.userTable u.header u.normals u.lowerPref u.upperPref
    (if u.header.oob then u.oobPref else 0)

/-- The code table segment data (`serCodeTable`). -/
def data (u : UserTable) : List UInt8 :=
  serCodeTable u.header u.normals u.lowerPref u.upperPref u.oobPref

/-- The normal lines form the chain the parser reads (module doc): every line but the last
starts below HTHIGH and the last one ends at or past it; no lines when HTLOW ≥ HTHIGH. -/
def chainOk (u : UserTable) : Bool :=
  let ls := u.normals
  match ls.getLast? with
  | none => decide (u.header.high ≤ u.header.low)
  | some l =>
    ls.all (fun x => decide (x.rangeLow < u.header.high)) &&
      decide (u.header.high ≤ l.rangeLow + 2 ^ l.rangeLen)

/-- Every field fits its width: HTPS and HTRS in 1–8, each `PREFLEN` below `2^HTPS`, each
`RANGELEN` below `2^HTRS`, HTLOW and HTHIGH signed 32-bit values. -/
def fieldsOk (u : UserTable) : Bool :=
  let hd := u.header
  let ps := hd.prefixSize
  decide (1 ≤ ps ∧ ps ≤ 8 ∧ 1 ≤ hd.rangeSize ∧ hd.rangeSize ≤ 8) &&
    u.lines.all (fun (p, r) => decide (p < 2 ^ ps ∧ r < 2 ^ hd.rangeSize)) &&
    decide (u.lowerPref < 2 ^ ps ∧ u.upperPref < 2 ^ ps ∧ u.oobPref < 2 ^ ps) &&
    decide (-2147483648 ≤ hd.low ∧ hd.low < 2147483648 ∧ -2147483648 ≤ hd.high ∧
      hd.high < 2147483648)

end UserTable

/-! ## Checks -/

/-- A sample user table: HTPS 3, HTRS 4, HTLOW −5, HTHIGH 30, OOB; normal lines
`(2, 2) (2, 3) (3, 4) (4, 3)` cover −5 … 30. -/
def sampleTable : UserTable :=
  { header := { oob := true, prefixSize := 3, rangeSize := 4, low := -5, high := 30 },
    lines := [(2, 2), (2, 3), (3, 4), (4, 3)], lowerPref := 5, upperPref := 5, oobPref := 4 }

#guard sampleTable.chainOk && sampleTable.fieldsOk
#guard sampleTable.normals.map (·.rangeLow) == [-5, -1, 7, 23]
-- the segment data parses back to the table (B.2), and B.3 assigns it codes
#guard match JBIG2.Huffman.parseCodeTable Limits.default
    (Reader.ofByteArray (pack sampleTable.data)) with
  | .ok (t, _, r) => t == sampleTable.toTable && r.pos == sampleTable.data.length
  | .error _ => false
-- retention bits: short form 5 bits, long form whole bytes
#guard retentionBits false true [true] == [true, true, false, false, false]
#guard (retentionBits true false (List.replicate 9 true)).length == 16
-- headers: number, references, data length as written
#guard (Builder.add {} .pageInfo 1 [1, 2, 3]).2.segs.toList.map (·.header.dataLength) ==
  [some 3]
#guard
  let (n0, b) := Builder.add {} .intermediateGeneric 1 [] (retainSelf := true)
  let (n1, b) := b.add .immediateRefine 1 [] (refs := [n0])
  (n0, n1, b.segs.toList.map (·.header.referred)) == (0, 1, [[], [0]])

end JBIG2.Encode.File
