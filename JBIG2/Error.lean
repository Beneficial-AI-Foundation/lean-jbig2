/-!
# Errors as data (Plan.md §3 rule 6, §4 S3 and S5)

Every failure of the decoder is a value of `JBIG2.Error`, never an exception or a panic
(Plan.md §3 rule 1). An error is **pure data**: a kind, the pipeline stage that produced it
(the stage diagram of Plan.md §3), a byte offset into the input and two numbers. It contains
no `String`: no text is ever built from stream contents (Plan.md §3 rule 6), so the resource
theorem (S3) has no diagnostic text to account for. Rendering an error for people is the
caller's business (tests, tools), outside `JBIG2/`.

Resource limits (`JBIG2.Limits`, Plan.md §3 rule 3) are reported with the kind
`ErrorKind.limitExceeded k`, where the `LimitKind` `k` names the field of `Limits` that
tripped, `a` is the requested value and `b` the bound. The limit kinds are defined here so
that this module has no project imports; `JBIG2/Limits.lean` maps each kind to its field.

Stage names follow the clauses of ITU-T T.88 (08/2018) that each stage implements: Annex D
(file organisation), 7.2–7.4 (segments), Annex E (MQ), Annex A (integers), Annex B
(Huffman), 6.2.6 (MMR), 6.2–6.7 (regions and dictionaries), clause 8 (page make-up).
-/

namespace JBIG2

/-- The pipeline stage at which an error arose (Plan.md §3, the stage diagram). -/
inductive Stage where
  /-- Top-level entry points: argument checks before any stage runs. -/
  | decode
  /-- File header and organisation (sequential, random-access, embedded) → segments
  (T.88 Annex D). -/
  | file
  /-- Segment headers, referred-to segments, page association, segment data headers
  (T.88 7.2, 7.3, 7.4). -/
  | segment
  /-- The segment graph checked against `Limits` before decoding (T.88 7.3, 7.4; the
  "Structure" stage of Plan.md §3, `structure` being a keyword). -/
  | segmentGraph
  /-- MQ arithmetic decoder (T.88 Annex E). -/
  | mq
  /-- Arithmetic integer and symbol-ID decoding (T.88 Annex A). -/
  | intDecode
  /-- Standard and user-supplied Huffman tables and decoding (T.88 Annex B). -/
  | huffman
  /-- MMR (T.6) two-dimensional coding (T.88 6.2.6). -/
  | mmr
  /-- Generic region decoding (T.88 6.2). -/
  | generic
  /-- Generic refinement region decoding (T.88 6.3). -/
  | refine
  /-- Symbol dictionary decoding (T.88 6.5). -/
  | symbolDict
  /-- Text region decoding (T.88 6.4). -/
  | text
  /-- Pattern dictionary decoding (T.88 6.7). -/
  | patternDict
  /-- Halftone region decoding, including the grey-scale image (T.88 6.6, Annex C). -/
  | halftone
  /-- Page make-up: page bitmap, stripes, combination operators (T.88 clause 8). -/
  | page
  deriving Repr, DecidableEq, Inhabited

/-- Which resource limit was exceeded (Plan.md §3 rule 3, §4 S3). Each kind corresponds to
exactly one field of `JBIG2.Limits` (see `Limits.get`). -/
inductive LimitKind where
  /-- Width or height of a page or region bitmap (`Limits.maxPageSide`). -/
  | pageSide
  /-- Area in pixels of a page or region bitmap (`Limits.maxPageArea`). -/
  | pageArea
  /-- Pages in one input (`Limits.maxPages`). -/
  | pages
  /-- Segments in one input, global segments included (`Limits.maxSegments`). -/
  | segments
  /-- Referred-to segments of one segment (`Limits.maxReferredSegments`). -/
  | referredSegments
  /-- New or exported symbols of one symbol dictionary (`Limits.maxSymbolsPerDict`). -/
  | symbolsPerDict
  /-- Symbols available to one dictionary or text region, summed over every referred
  dictionary (`Limits.maxSymbolsTotal`). -/
  | symbolsTotal
  /-- Width or height of one symbol (`Limits.maxSymbolSide`). -/
  | symbolSide
  /-- Symbol instances of one text region (`Limits.maxTextInstances`). -/
  | textInstances
  /-- Patterns of one pattern dictionary (`Limits.maxPatterns`). -/
  | patterns
  /-- Cells of one halftone grid (`Limits.maxGridCells`). -/
  | gridCells
  /-- Lines of one Huffman table (`Limits.maxHuffmanLines`). -/
  | huffmanLines
  /-- Bytes of bitmaps retained across segments (`Limits.maxRetainedBytes`). -/
  | retainedBytes
  /-- Bytes of decoded output (`Limits.maxDecodedBytes`). -/
  | decodedBytes
  /-- Work units of one stage invocation (`Limits.maxWork`). -/
  | work
  deriving Repr, DecidableEq, Inhabited

/-- The kind of an error (Plan.md §3 rule 6). Classification is by constructor, never by
text. -/
inductive ErrorKind where
  /-- The input ended before a structure it declares was complete (a header, a segment's
  data, a coded bitstream). -/
  | truncated
  /-- The input violates T.88: a reserved value, an inconsistent length, a reference to a
  segment that does not precede it, an impossible parameter combination. -/
  | malformed
  /-- A valid feature that this decoder deliberately leaves out (Plan.md §1). Never used for
  an input the specification decodes (Plan.md §3 rule 5). -/
  | unsupported
  /-- A declared or derived quantity exceeds the bound of the limit `limit` (Plan.md §3
  rule 3). Reported before anything of that size is allocated. -/
  | limitExceeded (limit : LimitKind)
  deriving Repr, DecidableEq, Inhabited

/-- An error of the decoder: pure data, no text (Plan.md §3 rule 6). -/
structure Error where
  /-- What went wrong. -/
  kind : ErrorKind
  /-- The stage that reported the error. -/
  stage : Stage
  /-- Byte offset into the input at which the error was detected, or 0 when the error is not
  tied to a position. -/
  offset : Nat := 0
  /-- First detail number. For `limitExceeded`: the requested value. Otherwise a
  stage-specific value (e.g. the offending field's value), or 0. -/
  a : Nat := 0
  /-- Second detail number. For `limitExceeded`: the bound that was exceeded. Otherwise a
  stage-specific value (e.g. a segment number), or 0. -/
  b : Nat := 0
  deriving Repr, DecidableEq, Inhabited

namespace Error

/-- A truncation error at a stage and byte offset, with optional detail numbers. -/
def truncated (stage : Stage) (offset : Nat := 0) (a b : Nat := 0) : Error :=
  { kind := .truncated, stage, offset, a, b }

/-- A malformed-input error at a stage and byte offset, with optional detail numbers. -/
def malformed (stage : Stage) (offset : Nat := 0) (a b : Nat := 0) : Error :=
  { kind := .malformed, stage, offset, a, b }

/-- An unsupported-feature error at a stage and byte offset, with optional detail numbers. -/
def unsupported (stage : Stage) (offset : Nat := 0) (a b : Nat := 0) : Error :=
  { kind := .unsupported, stage, offset, a, b }

/-- A limit error: `requested` exceeds `bound` for the limit `limit` (Plan.md §3 rule 3). -/
def limitExceeded (limit : LimitKind) (stage : Stage) (offset : Nat)
    (requested bound : Nat) : Error :=
  { kind := .limitExceeded limit, stage, offset, a := requested, b := bound }

/-- Whether an error is a resource-limit error. -/
def isLimit (e : Error) : Bool :=
  match e.kind with
  | .limitExceeded _ => true
  | _ => false

/-- The limit that was exceeded, if the error is a limit error. -/
def limit? (e : Error) : Option LimitKind :=
  match e.kind with
  | .limitExceeded k => some k
  | _ => none

end Error

end JBIG2
