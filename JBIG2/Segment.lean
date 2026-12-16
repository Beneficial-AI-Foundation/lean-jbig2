import JBIG2.Bytes
import JBIG2.Limits

/-!
# Segment headers (Plan.md §3 "Segment" stage, §5.2 "Segments and pages"; T.88 7.2, 7.3; task 1.2)

The parser of the segment header (T.88 7.2) and the enumeration of segment types (T.88 7.3).
Clause numbers are those of T.88 (08/2018) as quoted by secondary sources — the T.88 text was
not available when this was written (`docs/standard.md` §1): the field layout follows
SerenityOS `JBIG2Loader.cpp`, jbig2dec `jbig2_segment.c` and hayro-jbig2 `segment.rs` at the
commits pinned in `docs/standard.md` §1.2. Re-check against the text when it arrives.

Layout of a segment header (all multi-byte fields big-endian):

* 7.2.2 segment number: 4 bytes.
* 7.2.3 flags: 1 byte. Bits 0–5 the segment type (7.3); bit 6 the page association field
  size (1 = 4 bytes, 0 = 1 byte); bit 7 "deferred non-retain" (SerenityOS: "retained only by
  itself and its extension segments"; jbig2dec ignores it; hayro reads it as a retain flag).
  No bit of this byte is reserved; bit 7 is parsed and kept, never rejected
  (`docs/standard.md` §3).
* 7.2.4 referred-to segment count and retention flags. Short form: one byte, bits 5–7 the
  count `c ≤ 4`, bits 0–4 retention bits (bit 0 for this segment, bit `i` for the `i`-th
  referred-to segment). Count field values 5 and 6 are invalid (`malformed`, SerenityOS and
  hayro). Long form: count field 7, then the remaining 29 bits of a 4-byte big-endian word
  are the count `c`, followed by `⌈(c + 1) / 8⌉` bytes of retention bits (bit 0 of the
  first byte for this segment, then one bit per referred-to segment, least significant bit
  of each byte first — SerenityOS; the short form uses the same order).
* 7.2.5 referred-to segment numbers: `c` numbers of 1 byte if this segment's number is at
  most 256, 2 bytes if at most 65536, else 4 bytes (`refWidth`).
* 7.2.6 page association: 1 or 4 bytes (flags bit 6).
* 7.2.7 data length: 4 bytes; `0xFFFFFFFF` means "unknown", allowed only for an immediate
  generic region (type 38). Any other type with that value is `malformed` (SerenityOS;
  hayro in strict mode; the corpus's only other instance is hayro's
  `lenient_unknown_length_intermediate`, a lenient case).

**Strictness.** Rejected here: count field 5 or 6; the unknown length on a type other than
38; truncation; a count above `Limits.maxReferredSegments` (checked before anything is read
for the references, `Limits.check … .referredSegments`). **Not** rejected here: reserved
segment types (kept as `SegmentType.reserved n`; task 1.6 rejects them), references to
segments with an equal or higher number and page-association rules (the graph check of
task 1.6, Plan.md §8 item 9), and retention bits that refer to no segment (the unused bits
of the short-form byte and of the last long-form byte). SerenityOS rejects non-zero unused
bits, but the second segment-header example quoted by hayro's tests (`E0 00 00 09 02 FD`,
apparently T.88 7.2.8) sets them, so they are kept verbatim instead.

**Record and round trip (task 1.7).** `SegmentHeader` keeps every choice the encoder makes
that the values do not determine, so that `parse (serialise h) = h` holds as an equality
for well-formed `h`: the page association width (`pageAssocLong`, a 4-byte field may hold a
small page number), the form of the count field (`longForm`, the long form may hold a count
≤ 4) and every retention bit as read, unused ones included (`retention`). The referred-to
number width is not a choice (`refWidth number`). A well-formed record (for 1.7) has:
`number < 2³²`; `type.toCode < 64` and `SegmentType.ofCode type.toCode = type`
(`SegmentType.ofCode_toCode`); every referred number `< 256 ^ refWidth number`;
`retention.length = 5` with `referred.length ≤ 4` (short form) or
`retention.length = 8 * ((referred.length + 8) / 8)` with `referred.length < 2²⁹` (long form);
`page < 256` unless `pageAssocLong`, `page < 2³²`; `dataLength = some n` with
`n < 0xFFFFFFFF`, or `none` with `type = .immediateGeneric`; `referred.length` within
`Limits.maxReferredSegments`. `parseHeader` is a plain `do` block over `Reader.u8/u16/u32`
and two structurally recursive helpers, the shape the `rd_*` kit of `JBIG2/Bytes.lean`
needs.

Proved here: `parseHeader_spec` (a successful parse advances by exactly
`SegmentHeader.encodedSize`, at least 11 bytes — progress — and keeps buffer, end and
stage), `parseHeader_referred_le` (the reference count is within the limit),
`parseHeader_retention_length` (`referred.length + 1 ≤ retention.length`), the width lemmas
`refWidth_eq`, `readRefNum_spec`, `readRefs_spec`, and `SegmentType.toCode_ofCode`.
-/

namespace JBIG2

/-! ## Segment types (T.88 7.3) -/

/-- The segment types of T.88 7.3 (numbers from SerenityOS `JBIG2Shared.h`, matching jbig2dec
and hayro-jbig2; `docs/standard.md` §5). Every other value of the 6-bit type field is kept as
`reserved n`, so unknown types survive a parse ∘ serialise round trip. -/
inductive SegmentType where
  /-- 0: symbol dictionary (7.4.2). -/
  | symbolDict
  /-- 4: intermediate text region (7.4.3). -/
  | intermediateText
  /-- 6: immediate text region. -/
  | immediateText
  /-- 7: immediate lossless text region. -/
  | immediateLosslessText
  /-- 16: pattern dictionary (7.4.4). -/
  | patternDict
  /-- 20: intermediate halftone region (7.4.5). -/
  | intermediateHalftone
  /-- 22: immediate halftone region. -/
  | immediateHalftone
  /-- 23: immediate lossless halftone region. -/
  | immediateLosslessHalftone
  /-- 36: intermediate generic region (7.4.6). -/
  | intermediateGeneric
  /-- 38: immediate generic region (the only type that may have an unknown length, 7.2.7). -/
  | immediateGeneric
  /-- 39: immediate lossless generic region. -/
  | immediateLosslessGeneric
  /-- 40: intermediate generic refinement region (7.4.7). -/
  | intermediateRefine
  /-- 42: immediate generic refinement region. -/
  | immediateRefine
  /-- 43: immediate lossless generic refinement region. -/
  | immediateLosslessRefine
  /-- 48: page information (7.4.8). -/
  | pageInfo
  /-- 49: end of page (7.4.9). -/
  | endOfPage
  /-- 50: end of stripe (7.4.10). -/
  | endOfStripe
  /-- 51: end of file (7.4.11). -/
  | endOfFile
  /-- 52: profiles (7.4.12). -/
  | profiles
  /-- 53: tables, a user-supplied Huffman code table (7.4.13). -/
  | tables
  /-- 54: colour palette (T.88 08/2018, from Amd 3; subclause not identified). -/
  | colourPalette
  /-- 62: extension (7.4.14). -/
  | extension
  /-- Any other type number (reserved by 7.3), kept verbatim. -/
  | reserved (code : Nat)
  deriving Repr, DecidableEq, Inhabited

namespace SegmentType

/-- The segment type denoted by a type number (bits 0–5 of the flags byte). -/
def ofCode : Nat → SegmentType
  | 0 => .symbolDict
  | 4 => .intermediateText
  | 6 => .immediateText
  | 7 => .immediateLosslessText
  | 16 => .patternDict
  | 20 => .intermediateHalftone
  | 22 => .immediateHalftone
  | 23 => .immediateLosslessHalftone
  | 36 => .intermediateGeneric
  | 38 => .immediateGeneric
  | 39 => .immediateLosslessGeneric
  | 40 => .intermediateRefine
  | 42 => .immediateRefine
  | 43 => .immediateLosslessRefine
  | 48 => .pageInfo
  | 49 => .endOfPage
  | 50 => .endOfStripe
  | 51 => .endOfFile
  | 52 => .profiles
  | 53 => .tables
  | 54 => .colourPalette
  | 62 => .extension
  | n => .reserved n

/-- The type number of a segment type. -/
def toCode : SegmentType → Nat
  | .symbolDict => 0
  | .intermediateText => 4
  | .immediateText => 6
  | .immediateLosslessText => 7
  | .patternDict => 16
  | .intermediateHalftone => 20
  | .immediateHalftone => 22
  | .immediateLosslessHalftone => 23
  | .intermediateGeneric => 36
  | .immediateGeneric => 38
  | .immediateLosslessGeneric => 39
  | .intermediateRefine => 40
  | .immediateRefine => 42
  | .immediateLosslessRefine => 43
  | .pageInfo => 48
  | .endOfPage => 49
  | .endOfStripe => 50
  | .endOfFile => 51
  | .profiles => 52
  | .tables => 53
  | .colourPalette => 54
  | .extension => 62
  | .reserved n => n

/-- Whether the type is one of the values defined by 7.3 (not `reserved`). -/
def isDefined : SegmentType → Bool
  | .reserved _ => false
  | _ => true

/-- Decoding then encoding a type number gives it back, for every number. -/
theorem toCode_ofCode (n : Nat) : (ofCode n).toCode = n := by
  unfold ofCode; split <;> rfl

/-- Encoding then decoding gives the type back for every defined type (for `reserved n` it
holds exactly when `n` is not a defined number, which is part of well-formedness). -/
theorem ofCode_toCode {t : SegmentType} (h : t.isDefined = true) : ofCode t.toCode = t := by
  cases t <;> first | rfl | simp [isDefined] at h

end SegmentType

/-! ## The header record -/

/-- A parsed segment header (T.88 7.2), with every encoding choice kept for an exact
parse ∘ serialise round trip (module doc). -/
structure SegmentHeader where
  /-- Segment number (7.2.2), below 2³². -/
  number : Nat
  /-- Segment type (flags bits 0–5, 7.3). -/
  type : SegmentType
  /-- Flags bit 7, "deferred non-retain" (7.2.3; kept, not interpreted here). -/
  deferredNonRetain : Bool
  /-- Flags bit 6: the page association field is 4 bytes (else 1 byte) (7.2.6). -/
  pageAssocLong : Bool
  /-- The referred-to count was written in the long (4-byte) form (7.2.4). -/
  longForm : Bool
  /-- Every retention bit as read (7.2.4): index 0 for this segment, index `i + 1` for the
  `i`-th referred-to segment, then unused bits (5 bits in the short form, 8 per byte in the
  long form). -/
  retention : List Bool
  /-- Referred-to segment numbers, in order (7.2.5). -/
  referred : List Nat
  /-- Page association (7.2.6); 0 = no page. -/
  page : Nat
  /-- Data length (7.2.7); `none` for the unknown-length value `0xFFFFFFFF`. -/
  dataLength : Option Nat
  deriving Repr, DecidableEq, Inhabited

/-- Width in bytes of each referred-to segment number, determined by the referring segment's
own number (7.2.5): 1 if at most 256, 2 if at most 65536, else 4. -/
def refWidth (number : Nat) : Nat :=
  if number ≤ 256 then 1 else if number ≤ 65536 then 2 else 4

namespace SegmentHeader

/-- The retention bit of this segment (7.2.4 bit 0). -/
def retainSelf (h : SegmentHeader) : Bool := h.retention.getD 0 false

/-- The retention bit of the `i`-th referred-to segment (from 0). -/
def retainsReferred (h : SegmentHeader) (i : Nat) : Bool := h.retention.getD (i + 1) false

/-- Size in bytes of the count-and-retention field (7.2.4). -/
def countFieldSize (h : SegmentHeader) : Nat :=
  if h.longForm then 4 + h.retention.length / 8 else 1

/-- Size in bytes of the whole encoded header, as `parseHeader` consumes it
(`parseHeader_spec`). -/
def encodedSize (h : SegmentHeader) : Nat :=
  4 + 1 + h.countFieldSize + h.referred.length * refWidth h.number +
    (if h.pageAssocLong then 4 else 1) + 4

/-- Every header takes at least 11 bytes. -/
theorem encodedSize_ge (h : SegmentHeader) : 11 ≤ h.encodedSize := by
  unfold encodedSize countFieldSize; split <;> split <;> omega

end SegmentHeader

/-! ## Parser -/

/-- `r'` is `r` advanced by exactly `n` bytes, with buffer, end and stage unchanged. -/
def Adv (r r' : Reader) (n : Nat) : Prop :=
  r'.pos = r.pos + n ∧ r'.stop = r.stop ∧ r'.data = r.data ∧ r'.stage = r.stage

/-- Advances compose. -/
theorem Adv.trans {r r' r'' : Reader} {m n : Nat} (h1 : Adv r r' m) (h2 : Adv r' r'' n) :
    Adv r r'' (m + n) := by
  obtain ⟨a, b, c, d⟩ := h1; obtain ⟨e, f, g, i⟩ := h2
  exact ⟨by omega, f.trans b, g.trans c, i.trans d⟩


/-- The width lemma: `refWidth` is 1, 2 or 4 by the segment number's range (7.2.5). -/
theorem refWidth_eq (n : Nat) :
    (n ≤ 256 → refWidth n = 1) ∧ (256 < n → n ≤ 65536 → refWidth n = 2) ∧
    (65536 < n → refWidth n = 4) := by
  unfold refWidth
  refine ⟨fun h => by simp [h], fun h1 h2 => ?_, fun h => ?_⟩
  · simp [show ¬ n ≤ 256 by omega, h2]
  · simp [show ¬ n ≤ 256 by omega, show ¬ n ≤ 65536 by omega]

/-- Reads one referred-to segment number, of the width `refWidth number` (7.2.5). -/
def readRefNum (number : Nat) (r : Reader) : Except Error (Nat × Reader) :=
  if number ≤ 256 then r.u8 else if number ≤ 65536 then r.u16 else r.u32

/-- Reads `k` referred-to segment numbers (7.2.5). Structural on `k`. -/
def readRefs (number : Nat) : Nat → Reader → Except Error (List Nat × Reader)
  | 0, r => .ok ([], r)
  | k + 1, r => do
    let (v, r) ← readRefNum number r
    let (vs, r) ← readRefs number k r
    pure (v :: vs, r)

/-- The 8 bits of a byte value, least significant first (the order of the retention bits,
7.2.4). -/
def bitsLSB (b : Nat) : List Bool :=
  [b % 2 == 1, b / 2 % 2 == 1, b / 4 % 2 == 1, b / 8 % 2 == 1,
   b / 16 % 2 == 1, b / 32 % 2 == 1, b / 64 % 2 == 1, b / 128 % 2 == 1]

/-- Reads `k` bytes of retention bits, each least significant bit first (7.2.4 long form).
Structural on `k`. -/
def readRetention : Nat → Reader → Except Error (List Bool × Reader)
  | 0, r => .ok ([], r)
  | k + 1, r => do
    let (b, r) ← r.u8
    let (bs, r) ← readRetention k r
    pure (bitsLSB b ++ bs, r)

/-- Reads the page association field (7.2.6): 4 bytes if `long`, else 1 byte. -/
def readPage (long : Bool) (r : Reader) : Except Error (Nat × Reader) :=
  if long then r.u32 else r.u8

/-- A successful `readPage long` advances by 4 bytes if `long`, else by 1. -/
theorem readPage_spec {long : Bool} {r r' : Reader} {v : Nat}
    (h : readPage long r = .ok (v, r')) : Adv r r' (if long then 4 else 1) := by
  unfold readPage at h
  cases long
  · obtain ⟨a, b, c, d, -⟩ := Reader.u8_spec h; exact ⟨a, b, c, d⟩
  · obtain ⟨a, b, c, d, -⟩ := Reader.u32_spec h; exact ⟨a, b, c, d⟩

/-- The 29-bit long-form count (7.2.4) from the first byte (low 5 bits), the second byte and
the last two bytes of the 4-byte field. -/
def longCount (c0 c1 c23 : Nat) : Nat := ((c0 % 32) * 256 + c1) * 65536 + c23

/-- Reads the referred-to count and retention field (7.2.4): returns
`(longForm, count, retention bits)`. The count is checked against
`Limits.maxReferredSegments` before the retention bytes and the references are read; count
field 5 or 6 is `malformed` (offset = the field, `a` = the value). -/
def readCount (L : Limits) (r : Reader) :
    Except Error ((Bool × Nat × List Bool) × Reader) := do
  let start := r.pos
  let (c0, r) ← r.u8
  if c0 / 32 = 7 then
    let (c1, r) ← r.u8
    let (c23, r) ← r.u16
    let count := longCount c0 c1 c23
    L.check .referredSegments count .segment start
    let (bits, r) ← readRetention ((count + 8) / 8) r
    pure ((true, count, bits), r)
  else if c0 / 32 ≤ 4 then
    let count := c0 / 32
    L.check .referredSegments count .segment start
    pure ((false, count, (bitsLSB c0).take 5), r)
  else
    throw (Error.malformed .segment start (c0 / 32))

/-- Parses one segment header (T.88 7.2) from the reader's position; returns the header and
the reader just past it (at the segment's data). Errors: `truncated` (reader stage, offset
of the failed read), `malformed` (stage `segment`: count field 5 or 6; unknown data length
on a type other than 38 — offset of the length field, `a` = the type number), and
`limitExceeded .referredSegments`. -/
def parseHeader (L : Limits) (r : Reader) : Except Error (SegmentHeader × Reader) := do
  let (number, r) ← r.u32
  let (flags, r) ← r.u8
  let ((longForm, count, retention), r) ← readCount L r
  let (referred, r) ← readRefs number count r
  let (page, r) ← readPage (flags / 64 % 2 = 1) r
  let lenPos := r.pos
  let (len, r) ← r.u32
  if len = 0xFFFFFFFF ∧ flags % 64 ≠ 38 then
    throw (Error.malformed .segment lenPos (flags % 64))
  pure ({ number, type := SegmentType.ofCode (flags % 64),
          deferredNonRetain := flags / 128 % 2 = 1,
          pageAssocLong := flags / 64 % 2 = 1,
          longForm, retention, referred, page,
          dataLength := if len = 0xFFFFFFFF then none else some len }, r)

/-! ## Progress and shape lemmas -/

/-- A successful `readRefNum number` advances by exactly `refWidth number` bytes. -/
theorem readRefNum_spec {number : Nat} {r r' : Reader} {v : Nat}
    (h : readRefNum number r = .ok (v, r')) : Adv r r' (refWidth number) := by
  unfold readRefNum at h; unfold refWidth
  split at h
  · obtain ⟨a, b, c, d, -⟩ := Reader.u8_spec h
    simp only [*, ↓reduceIte]; exact ⟨a, b, c, d⟩
  · split at h
    · obtain ⟨a, b, c, d, -⟩ := Reader.u16_spec h
      simp only [*, ↓reduceIte]; exact ⟨a, b, c, d⟩
    · obtain ⟨a, b, c, d, -⟩ := Reader.u32_spec h
      simp only [*, ↓reduceIte]; exact ⟨a, b, c, d⟩

/-- A successful `readRefs number k` returns `k` numbers and advances by exactly
`k * refWidth number` bytes. -/
theorem readRefs_spec {number : Nat} : ∀ {k : Nat} {r r' : Reader} {vs : List Nat},
    readRefs number k r = .ok (vs, r') → vs.length = k ∧ Adv r r' (k * refWidth number)
  | 0, r, r', vs, h => by
    simp only [readRefs, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, by simp, rfl, rfl, rfl⟩
  | k + 1, r, r', vs, h => by
    simp only [readRefs, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i p hp
      split at h
      · cases h
      · rename_i q hq
        simp only [pure, Except.pure, Except.ok.injEq] at h
        cases h
        obtain ⟨hl, ha⟩ := readRefs_spec hq
        have hb := Adv.trans (readRefNum_spec hp) ha
        refine ⟨by simp [hl], ?_⟩
        have e : refWidth number + k * refWidth number = (k + 1) * refWidth number := by
          rw [Nat.succ_mul]; omega
        rw [← e]; exact hb

/-- A successful `readRetention k` returns `8 * k` bits and advances by exactly `k` bytes. -/
theorem readRetention_spec : ∀ {k : Nat} {r r' : Reader} {bs : List Bool},
    readRetention k r = .ok (bs, r') → bs.length = 8 * k ∧ Adv r r' k
  | 0, r, r', bs, h => by
    simp only [readRetention, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, by simp, rfl, rfl, rfl⟩
  | k + 1, r, r', bs, h => by
    simp only [readRetention, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i p hp
      split at h
      · cases h
      · rename_i q hq
        simp only [pure, Except.pure, Except.ok.injEq] at h
        cases h
        obtain ⟨hl, ha⟩ := readRetention_spec hq
        obtain ⟨a, b, c, d, -⟩ := Reader.u8_spec hp
        have hb := Adv.trans (⟨a, b, c, d⟩ : Adv r p.2 1) ha
        refine ⟨by simp [bitsLSB, hl]; omega, ?_⟩
        rw [Nat.add_comm]; exact hb

/-- A successful `readCount` returns a count within `Limits.maxReferredSegments`, retention
bits for this segment and every referred-to one, and advances by exactly the size of the
field (1 byte in the short form, `4 + bits / 8` in the long form). -/
theorem readCount_spec {L : Limits} {r r' : Reader} {lf : Bool} {count : Nat}
    {bits : List Bool} (h : readCount L r = .ok ((lf, count, bits), r')) :
    count ≤ L.maxReferredSegments ∧ count + 1 ≤ bits.length ∧
    (lf = false → bits.length = 5) ∧
    Adv r r' (if lf then 4 + bits.length / 8 else 1) := by
  simp only [readCount, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i p hp
    obtain ⟨a1, b1, c1, d1, lt1⟩ := Reader.u8_spec hp
    have adv1 : Adv r p.2 1 := ⟨a1, b1, c1, d1⟩
    split at h
    · rename_i h7
      split at h
      · cases h
      · rename_i q hq
        obtain ⟨a2, b2, c2, d2, -⟩ := Reader.u8_spec hq
        split at h
        · cases h
        · rename_i s hs
          obtain ⟨a3, b3, c3, d3, -⟩ := Reader.u16_spec hs
          split at h
          · cases h
          · rename_i u hc
            split at h
            · cases h
            · rename_i w hw
              simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h
              have hcl : _ ≤ L.get .referredSegments := (Limits.check_ok_iff _ _ _ _ _).mp hc
              obtain ⟨hl, ha⟩ := readRetention_spec hw
              have := Adv.trans (Adv.trans (Adv.trans adv1 ⟨a2, b2, c2, d2⟩) ⟨a3, b3, c3, d3⟩) ha
              generalize longCount p.fst q.fst s.fst = c at hcl hl this ⊢
              generalize w.fst = bs at hl this ⊢
              refine ⟨hcl, by omega, by simp, ?_⟩
              simp only [↓reduceIte, hl]
              have e : 1 + 1 + 2 + (c + 8) / 8 = 4 + 8 * ((c + 8) / 8) / 8 := by omega
              rw [← e]; exact this
    · split at h
      · split at h
        · cases h
        · rename_i u hc
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h
          have hcl : _ ≤ L.get .referredSegments := (Limits.check_ok_iff _ _ _ _ _).mp hc
          refine ⟨hcl, ?_, fun _ => by simp [bitsLSB], by simpa using adv1⟩
          simp [bitsLSB]; omega
      · cases h

/-- **Progress and size**: a successful `parseHeader` advances the reader by exactly
`encodedSize` of the header returned (so by at least 11 bytes, `encodedSize_ge`), keeps
buffer, end and stage, and the header's reference list and retention bits are consistent. -/
theorem parseHeader_spec {L : Limits} {r r' : Reader} {hd : SegmentHeader}
    (h : parseHeader L r = .ok (hd, r')) :
    Adv r r' hd.encodedSize ∧ hd.referred.length ≤ L.maxReferredSegments ∧
    hd.referred.length + 1 ≤ hd.retention.length ∧
    (hd.longForm = false → hd.retention.length = 5) := by
  simp only [parseHeader, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i p1 h1
    obtain ⟨a1, b1, c1, d1, -⟩ := Reader.u32_spec h1
    split at h
    · cases h
    · rename_i p2 h2
      obtain ⟨a2, b2, c2, d2, -⟩ := Reader.u8_spec h2
      split at h
      · cases h
      · rename_i p3 h3
        obtain ⟨⟨lf, count, bits⟩, r3⟩ := p3
        obtain ⟨hc, hbl, h5, adv3⟩ := readCount_spec h3
        split at h
        · cases h
        · rename_i p4 h4
          obtain ⟨hl4, adv4⟩ := readRefs_spec h4
          split at h
          · cases h
          · rename_i p5 h5'
            have adv5 := readPage_spec h5'
            split at h
            · cases h
            · rename_i p6 h6
              obtain ⟨a6, b6, c6, d6, -⟩ := Reader.u32_spec h6
              split at h
              · cases h
              · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                refine ⟨?_, by simp [hl4]; exact hc, by simpa [hl4] using hbl, h5⟩
                have := Adv.trans (Adv.trans (Adv.trans (Adv.trans (Adv.trans
                  (⟨a1, b1, c1, d1⟩ : Adv r p1.2 4) ⟨a2, b2, c2, d2⟩) adv3) adv4) adv5)
                  (⟨a6, b6, c6, d6⟩ : Adv p5.2 p6.2 4)
                have e : SegmentHeader.encodedSize
                    { number := p1.1, type := SegmentType.ofCode (p2.1 % 64),
                      deferredNonRetain := decide (p2.1 / 128 % 2 = 1),
                      pageAssocLong := decide (p2.1 / 64 % 2 = 1), longForm := lf,
                      retention := bits, referred := p4.1, page := p5.1,
                      dataLength := if p6.1 = 4294967295 then none else some p6.1 } =
                    4 + 1 + (if lf = true then 4 + bits.length / 8 else 1) +
                      count * refWidth p1.1 + (if decide (p2.1 / 64 % 2 = 1) = true then 4 else 1) + 4 := by
                  simp only [SegmentHeader.encodedSize, SegmentHeader.countFieldSize, hl4,
                    decide_eq_true_eq]
                rw [e]; exact this

/-- **Progress**: a successful `parseHeader` advances the reader by at least 11 bytes. -/
theorem parseHeader_progress {L : Limits} {r r' : Reader} {hd : SegmentHeader}
    (h : parseHeader L r = .ok (hd, r')) : r.pos + 11 ≤ r'.pos := by
  have := (parseHeader_spec h).1.1; have := hd.encodedSize_ge; omega

/-- The number of referred-to segments of a parsed header is within the limit. -/
theorem parseHeader_referred_le {L : Limits} {r r' : Reader} {hd : SegmentHeader}
    (h : parseHeader L r = .ok (hd, r')) : hd.referred.length ≤ L.maxReferredSegments :=
  (parseHeader_spec h).2.1

/-- A parsed header has a retention bit for itself and for every referred-to segment. -/
theorem parseHeader_retention_length {L : Limits} {r r' : Reader} {hd : SegmentHeader}
    (h : parseHeader L r = .ok (hd, r')) : hd.referred.length + 1 ≤ hd.retention.length :=
  (parseHeader_spec h).2.2.1

end JBIG2
