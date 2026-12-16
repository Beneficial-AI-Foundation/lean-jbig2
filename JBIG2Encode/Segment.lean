import JBIG2.File
import JBIG2.PageInfo

/-!
# Reference serialisers: segment headers, file header, page information, end of stripe

Plan.md §4 (S-properties: parse ∘ serialise round trips), §5.3 (reference encoder, tests and
proofs only); T.88 7.2 (segment header), Annex D.4 (file header), 7.4.8 (page information),
7.4.9–7.4.11 (end of page, end of stripe, end of file); task 1.7a.

Each serialiser writes exactly the bytes its parser reads (`JBIG2/Segment.lean`,
`JBIG2/File.lean`, `JBIG2/PageInfo.lean`), as a `List UInt8` in the style of the round-trip kit
of `JBIG2/Bytes.lean` (`be16`, `be32`, `pack`). The records keep every encoding choice
(`SegmentHeader.pageAssocLong`, `longForm`, every retention bit), so for well-formed records
the round trip is an equality (`JBIG2Spec/SegmentRoundTrip.lean`).

Well-formedness predicates (`SegmentHeader.WF`, `FileHeader.WF`, `PageInfo.WF`) are the
conditions stated in the module docs of the parser modules, as `Prop` structures; the limit
conditions (`Limits.maxReferredSegments`, `maxPages`, `maxPageSide`, `maxPageArea`) are kept
apart (`SegmentHeader.WithinLimits`, `FileHeader.WithinLimits`, `PageInfo.WithinLimits`), so
that one record can be checked against several `Limits`. `PageFlags.encode` (the page flags
byte, 7.4.8.5) is defined here: the parser module has only the decoder.

Sources as in the parser modules (secondary only; the T.88 text was not available).
-/

namespace JBIG2.Encode

open JBIG2

/-! ## Bit packing of the retention flags (7.2.4) -/

/-- The value of a list of bits, least significant first (the inverse of `bitsLSB` on 8 bits). -/
def bitsByte : List Bool → Nat
  | [] => 0
  | b :: bs => b.toNat + 2 * bitsByte bs

/-- `k` bytes of retention bits, 8 bits per byte, least significant bit first (7.2.4 long
form); structural on `k`. -/
def serRetention : Nat → List Bool → List UInt8
  | 0, _ => []
  | k + 1, bs => UInt8.ofNat (bitsByte (bs.take 8)) :: serRetention k (bs.drop 8)

/-! ## Segment header (7.2) -/

namespace SegmentHeader

/-- The flags byte (7.2.3): type in bits 0–5, page association width in bit 6, deferred
non-retain in bit 7. -/
def flagsByte (h : JBIG2.SegmentHeader) : Nat :=
  h.type.toCode + 64 * h.pageAssocLong.toNat + 128 * h.deferredNonRetain.toNat

/-- The referred-to count and retention field (7.2.4): one byte `count · 32 + retention` in
the short form; in the long form the 4-byte word `7 · 2²⁹ + count` (written as two bytes and
a 16-bit value, the way `readCount` reads it) and `⌈(count + 1) / 8⌉` retention bytes. -/
def countField (h : JBIG2.SegmentHeader) : List UInt8 :=
  let c := h.referred.length
  if h.longForm then
    [UInt8.ofNat (224 + c / 16777216), UInt8.ofNat (c / 65536)] ++ be16 (c % 65536) ++
      serRetention ((c + 8) / 8) h.retention
  else [UInt8.ofNat (c * 32 + bitsByte h.retention)]

/-- The data length field value (7.2.7): `0xFFFFFFFF` for unknown. -/
def lengthField (h : JBIG2.SegmentHeader) : Nat := h.dataLength.getD 0xFFFFFFFF

/-- Well-formedness of a segment header (the module doc of `JBIG2/Segment.lean`), without
the limit condition (`WithinLimits`). -/
structure WF (h : JBIG2.SegmentHeader) : Prop where
  /-- The segment number is a 32-bit value. -/
  number_lt : h.number < 4294967296
  /-- The type number fits the 6-bit field. -/
  type_lt : h.type.toCode < 64
  /-- The type is the one its number denotes (no `reserved n` with a defined `n`). -/
  type_ofCode : SegmentType.ofCode h.type.toCode = h.type
  /-- Every referred-to number fits the width `refWidth number`. -/
  referred_lt : ∀ v ∈ h.referred, v < 256 ^ refWidth h.number
  /-- Short form: at most 4 references and 5 retention bits. -/
  short : h.longForm = false → h.referred.length ≤ 4 ∧ h.retention.length = 5
  /-- Long form: a 29-bit count and whole bytes of retention bits. -/
  long : h.longForm = true →
    h.referred.length < 536870912 ∧ h.retention.length = 8 * ((h.referred.length + 8) / 8)
  /-- A 1-byte page association field holds the page number. -/
  page_short : h.pageAssocLong = false → h.page < 256
  /-- The page number is a 32-bit value. -/
  page_lt : h.page < 4294967296
  /-- A known data length is a 32-bit value other than `0xFFFFFFFF`. -/
  length_some : ∀ n, h.dataLength = some n → n < 0xFFFFFFFF
  /-- Only an immediate generic region has an unknown data length. -/
  length_none : h.dataLength = none → h.type = .immediateGeneric

/-- The limit condition of `parseHeader`: the reference count within
`Limits.maxReferredSegments`. -/
def WithinLimits (L : Limits) (h : JBIG2.SegmentHeader) : Prop :=
  h.referred.length ≤ L.maxReferredSegments

end SegmentHeader

/-- One referred-to segment number, of width `refWidth number` (7.2.5). -/
def serRefNum (number v : Nat) : List UInt8 :=
  if number ≤ 256 then [UInt8.ofNat v] else if number ≤ 65536 then be16 v else be32 v

/-- The referred-to segment numbers (7.2.5). -/
def serRefs (number : Nat) : List Nat → List UInt8
  | [] => []
  | v :: vs => serRefNum number v ++ serRefs number vs

/-- The page association field (7.2.6): 4 bytes if `pageAssocLong`, else 1. -/
def serPage (long : Bool) (page : Nat) : List UInt8 :=
  if long then be32 page else [UInt8.ofNat page]

/-- Serialises a segment header (T.88 7.2): the bytes `parseHeader` reads. -/
def serialiseHeader (h : SegmentHeader) : List UInt8 :=
  be32 h.number ++ [UInt8.ofNat (SegmentHeader.flagsByte h)] ++ SegmentHeader.countField h ++
    serRefs h.number h.referred ++ serPage h.pageAssocLong h.page ++
    be32 (SegmentHeader.lengthField h)

/-! ## File header (D.4) -/

namespace FileHeader

/-- Well-formedness of a file header: a known page count is a 32-bit value. -/
def WF (fh : JBIG2.FileHeader) : Prop := ∀ n, fh.pageCount = some n → n < 4294967296

/-- The limit condition of `parseFileHeader`: a known page count within `Limits.maxPages`. -/
def WithinLimits (L : Limits) (fh : JBIG2.FileHeader) : Prop :=
  ∀ n, fh.pageCount = some n → n ≤ L.maxPages

end FileHeader

/-- Serialises a file header (T.88 D.4): the ID string, the flags byte
(`FileHeader.flags`) and the page count when known. -/
def serialiseFileHeader (fh : FileHeader) : List UInt8 :=
  be32 fileIdHi ++ be32 fileIdLo ++ [UInt8.ofNat fh.flags] ++
    (match fh.pageCount with
     | some n => be32 n
     | none => [])

/-! ## Page information (7.4.8) and the control segments (7.4.9–7.4.11) -/

/-- The page segment flags byte (T.88 7.4.8.5), bit 7 clear. -/
def PageFlags.encode (f : PageFlags) : Nat :=
  f.lossless.toNat + 2 * f.refinements.toNat + 4 * f.defaultPixel.toNat +
    8 * f.defaultOp.toNat + 32 * f.auxBuffers.toNat + 64 * f.opOverride.toNat

namespace PageInfo

/-- The page striping information field (7.4.8.6): bit 15 striped, bits 0–14 the maximum
stripe size. -/
def stripingField (p : JBIG2.PageInfo) : Nat := 32768 * p.striped.toNat + p.maxStripe

/-- Well-formedness of page information (the module doc of `JBIG2/PageInfo.lean`), without
the limit condition (`WithinLimits`). -/
structure WF (p : JBIG2.PageInfo) : Prop where
  /-- The width is a 32-bit value. -/
  width_lt : p.width < 4294967296
  /-- The height is a 32-bit value. -/
  height_lt : p.height < 4294967296
  /-- The X resolution is a 32-bit value. -/
  xRes_lt : p.xRes < 4294967296
  /-- The Y resolution is a 32-bit value. -/
  yRes_lt : p.yRes < 4294967296
  /-- The default operator is one of the four the 2-bit field holds. -/
  op_ne : p.flags.defaultOp ≠ .replace
  /-- The maximum stripe size fits 15 bits. -/
  maxStripe_lt : p.maxStripe < 32768
  /-- An unknown height requires striping (7.4.8.6). -/
  striped_of_unknown : p.height = unknownPageHeight → p.striped = true

/-- The limit condition of `parsePageInfo` (`checkPageSize`): width within
`maxPageSide`; for a known height also the height and the area. -/
def WithinLimits (L : Limits) (p : JBIG2.PageInfo) : Prop :=
  p.width ≤ L.maxPageSide ∧
    (p.height ≠ unknownPageHeight → p.height ≤ L.maxPageSide ∧ p.width * p.height ≤ L.maxPageArea)

end PageInfo

/-- Serialises page information (T.88 7.4.8): the 19 data bytes `parsePageInfo` reads. -/
def serialisePageInfo (p : PageInfo) : List UInt8 :=
  be32 p.width ++ be32 p.height ++ be32 p.xRes ++ be32 p.yRes ++
    [UInt8.ofNat (PageFlags.encode p.flags)] ++ be16 (PageInfo.stripingField p)

/-- Serialises an end-of-stripe segment's data (T.88 7.4.10): the 4-byte end row. -/
def serialiseEndOfStripe (e : EndOfStripe) : List UInt8 := be32 e.endRow

/-- The (empty) data of an end-of-page segment (T.88 7.4.9). -/
def serialiseEndOfPage : List UInt8 := []

/-- The (empty) data of an end-of-file segment (T.88 7.4.11). -/
def serialiseEndOfFile : List UInt8 := []

end JBIG2.Encode
