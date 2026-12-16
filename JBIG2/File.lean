import JBIG2.Segment

/-!
# File organisations → segments (Plan.md §3 "File" stage, §5.2 "Segments and pages"; T.88 Annex D, 7.2.7; task 1.3)

Turns a JBIG2 stream into the list of its segments: each segment's header (`parseHeader`,
T.88 7.2) and the byte range of its data part in the buffer it came from. Clause numbers
are those of T.88 (08/2018) as quoted by secondary sources — the T.88 text was not available
when this was written (`docs/standard.md` §1): the layout follows SerenityOS
`JBIG2Loader.cpp`, jbig2dec `jbig2.c` and hayro-jbig2 `file.rs`/`segment.rs` at the commits
pinned in `docs/standard.md` §1.2. Re-check against the text when it arrives.

**File header (D.4).** 8-byte ID string `97 4A 42 32 0D 0A 1A 0A` (D.4.1); flags byte
(D.4.2): bit 0 = sequential organisation (else random access), bit 1 = number of pages
unknown, bit 2 = "uses templates with 12 AT pixels" (Amd 2, extended template), bit 3 =
"contains coloured region segments" (Amd 3), bits 4–7 reserved; then, when bit 1 is 0, the
4-byte number of pages (D.4.3). Decisions (`docs/standard.md` §3): bit 2 is in scope and is
parsed and kept (`FileHeader.extTemplates`) — a declaration only; the generic region flags
govern decoding (jbig2dec refuses it, SerenityOS and hayro accept). Bit 3 → `unsupported`
(as jbig2dec; colour is out of scope, Plan.md §1). Reserved bits 4–7 non-zero → `malformed`
(SerenityOS and hayro; jbig2dec only warns). A declared page count above `Limits.maxPages`
→ `limitExceeded .pages`. A wrong ID string → `malformed` at the header's offset.

**Organisations.** Sequential (D.1): header, data, header, data, …. Random access (D.2):
every segment header first, up to and including the end-of-file segment, then every data
part in the same order. Embedded (D.3, the PDF form, ISO 32000-1 §7.4.7): no file header,
segments as in the sequential organisation; an optional globals stream (`/JBIG2Globals`) is
parsed first and its segments are marked `Source.globals`, the image stream's
`Source.main`, so the boundary is kept. In every organisation the list stops after an
end-of-file segment (type 51; jbig2dec, SerenityOS and hayro stop there too) or at the end
of the input. Bytes left after an end-of-file segment are not an error here: they are
counted in `ParsedFile.trailing` / `globalsTrailing` (jbig2dec warns "garbage beyond end of
file", SerenityOS and hayro ignore them); the structure check (1.6) and the triage of real
streams (7.4) decide. No other rule is checked here (segment order, references, page
association, end-of-page and end-of-file placement, the page count): that is task 1.6.

**Unknown data length (7.2.7).** Only an immediate generic region (type 38) may declare
`0xFFFFFFFF` (`parseHeader` rejects it elsewhere). Its data length is found by examining the
data: the 18th byte of the data part is the generic region flags byte (after the 17-byte
region information field, 7.4.1, 7.4.6.2): bit 0 MMR, bits 1–2 GBTEMPLATE, bit 4 EXTTEMPLATE.
The data ends with `00 00` (MMR) or `FF AC` (arithmetic) followed by a 4-byte row count, and
**the data length includes the marker and the row count** (jbig2dec, SerenityOS and hayro
agree). The search starts after the adaptive-template bytes, which may themselves contain
`FF AC` (hayro's `generic_unknown_length_custom_at`): 0 AT bytes with MMR, 8 for template 0,
24 for template 0 with EXTTEMPLATE (12 pairs, as hayro; the field's size is an open point of
`docs/standard.md`, Gotchas), else 2 — exactly hayro's `scan_for_immediate_generic_region_size`
(`unknownAtBytes`). jbig2dec starts right after the flags byte and SerenityOS one byte later;
both then mis-measure the custom-AT stream. The first marker at a position `q` with
`q + 6 ≤ end` wins (`scanEnd`); none → `truncated` at the data part's offset.

**Result.** `ParsedFile`: the optional file header, the `Array Segment` in stream order
(globals first), and the trailing byte counts. A `Segment` records its header, its `Source`,
the offset of its header, and `dataStart`/`dataLen` into the buffer of its source; later
stages read the data through `Input.dataReader`, a sub-`Reader` over exactly that range.
`parseFile_fits` and `parseEmbedded_spec` prove every range lies within its buffer, so
`Input.dataReader` then succeeds (`dataReader_ok`).

**Termination and limits.** The segment loops carry fuel `remaining + 1`, which always
suffices because every segment header takes at least 11 bytes (`parseHeader_progress`); the
fuel-exhausted branch returns an error and is unreachable. The marker scan carries fuel
`remaining + 1` as well, one byte per step. The number of segments (globals included) is
checked against `Limits.maxSegments` before each header is read (`limitExceeded .segments`,
stage `file`); `parseFile_count` and `parseEmbedded_spec` state the bound.

**Errors** are data (Plan.md §3 rule 6): stage `file` for this module's own errors and for
truncation of headers and data parts (the readers run with stage `file`); `parseHeader`'s
`malformed` errors keep stage `segment`.

**Round trip (task 1.7).** `FileHeader` keeps every bit the flags byte can carry apart from
the rejected ones; `FileHeader.flags` and `FileHeader.encodedSize` give its encoding. A
well-formed header (for 1.7) has `pageCount = some n` with `n < 2³²` and
`n ≤ L.maxPages`, or `none`. `parseFileHeader` is a plain `do` block over `Reader.u32`/`u8`
and one helper with an `if` (`readPageCount`), the shape the `rd_*` kit needs;
`parseFileHeader_spec` gives its size.
-/

namespace JBIG2

/-! ## File header (D.4) -/

/-- The file organisation declared by the file header (D.4.2 bit 0; D.1, D.2). -/
inductive Organisation where
  /-- D.1: each segment header is followed by its data. -/
  | sequential
  /-- D.2: all segment headers first, then all data parts in the same order. -/
  | randomAccess
  deriving Repr, DecidableEq, Inhabited

/-- A parsed file header (D.4), with every accepted flag kept for an exact round trip. -/
structure FileHeader where
  /-- Flags bit 0 (D.4.2). -/
  organisation : Organisation
  /-- Flags bit 2: "uses templates with 12 AT pixels" (Amd 2); informational. -/
  extTemplates : Bool
  /-- Number of pages (D.4.3); `none` when flags bit 1 says it is unknown. -/
  pageCount : Option Nat
  deriving Repr, DecidableEq, Inhabited

/-- First four bytes of the ID string (D.4.1), big-endian. -/
def fileIdHi : Nat := 0x974A4232

/-- Last four bytes of the ID string (D.4.1), big-endian. -/
def fileIdLo : Nat := 0x0D0A1A0A

/-- The 8-byte ID string of D.4.1. -/
def fileId : List UInt8 := [0x97, 0x4A, 0x42, 0x32, 0x0D, 0x0A, 0x1A, 0x0A]

namespace FileHeader

/-- The flags byte encoding this header (D.4.2). -/
def flags (h : FileHeader) : Nat :=
  (if h.organisation = .sequential then 1 else 0) + (if h.pageCount.isNone then 2 else 0) +
    (if h.extTemplates then 4 else 0)

/-- Size in bytes of the encoded header: 9, plus 4 when the page count is known. -/
def encodedSize (h : FileHeader) : Nat := if h.pageCount.isSome then 13 else 9

end FileHeader

/-- Whether a buffer starts with the ID string of D.4.1 (for callers that must tell a file
from an embedded stream, e.g. a PDF stream that wrongly carries a file header). -/
def startsWithFileId (d : ByteArray) : Bool :=
  d.data.toList.take 8 == fileId

/-- Reads the page count (D.4.3) unless the flags say it is unknown; the count is checked
against `Limits.maxPages`. -/
def readPageCount (L : Limits) (unknown : Bool) (r : Reader) :
    Except Error (Option Nat × Reader) :=
  if unknown then .ok (none, r) else do
    let pos := r.pos
    let (n, r) ← r.u32
    L.check .pages n .file pos
    pure (some n, r)

/-- Parses the file header (D.4) at the reader's position. Errors: `truncated`; `malformed`
(stage `file`) for a wrong ID string (offset of the header) or non-zero reserved flag bits
4–7 (offset of the flags byte, `a` = the flags); `unsupported` for the colour bit 3 (same
offset and `a`); `limitExceeded .pages`. -/
def parseFileHeader (L : Limits) (r : Reader) : Except Error (FileHeader × Reader) := do
  let start := r.pos
  let (a, r) ← r.u32
  let (b, r) ← r.u32
  if a ≠ fileIdHi ∨ b ≠ fileIdLo then throw (Error.malformed .file start)
  let (fl, r) ← r.u8
  if fl / 16 ≠ 0 then throw (Error.malformed .file (start + 8) fl)
  if fl / 8 % 2 = 1 then throw (Error.unsupported .file (start + 8) fl)
  let (pageCount, r) ← readPageCount L (fl / 2 % 2 = 1) r
  pure ({ organisation := if fl % 2 = 1 then .sequential else .randomAccess,
          extTemplates := fl / 4 % 2 = 1, pageCount }, r)

/-! ## Segments with data ranges -/

/-- Which buffer a segment came from: the embedded organisation's globals stream, or the
main stream (the file, or the PDF image stream). -/
inductive Source where
  /-- The globals stream (`/JBIG2Globals`), parsed first. -/
  | globals
  /-- The main stream. -/
  | main
  deriving Repr, DecidableEq, Inhabited

/-- A segment: its header and the byte range of its data part in the buffer of `source`. -/
structure Segment where
  /-- The segment header (7.2). -/
  header : SegmentHeader
  /-- The buffer the segment was read from. -/
  source : Source
  /-- Offset of the segment header in that buffer. -/
  headerStart : Nat
  /-- Offset of the data part in that buffer. -/
  dataStart : Nat
  /-- Length of the data part (for an unknown-length region, as measured, 7.2.7). -/
  dataLen : Nat
  deriving Repr, DecidableEq, Inhabited

/-- The input buffers: the main stream and, for the embedded organisation, the globals
stream (empty when absent). -/
structure Input where
  /-- The file, or the PDF image stream. -/
  main : ByteArray
  /-- The globals stream (empty when there is none). -/
  globals : ByteArray := ByteArray.empty

/-- The buffer of a source. -/
def Input.buffer (inp : Input) : Source → ByteArray
  | .globals => inp.globals
  | .main => inp.main

/-- A reader over exactly the data part of a segment (stage `segment`), positioned at
`dataStart` and ending at `dataStart + dataLen` of its source's buffer. Fails with
`truncated` only if the range is not within the buffer, which never happens for segments
returned by `parseFile`/`parseEmbedded` on the same input (`dataReader_ok`). -/
def Input.dataReader (inp : Input) (s : Segment) : Except Error Reader :=
  match (Reader.ofByteArray (inp.buffer s.source) .segment).skip s.dataStart with
  | .ok r => r.subReader s.dataLen
  | .error e => .error e

/-- The segments of a stream, in stream order (globals first). -/
structure ParsedFile where
  /-- The file header; `none` for the embedded organisation. -/
  header : Option FileHeader
  /-- Every segment, in the order read. -/
  segments : Array Segment
  /-- Bytes of the main stream after the last segment (only possible after an end-of-file
  segment). -/
  trailing : Nat
  /-- Bytes of the globals stream after its last segment. -/
  globalsTrailing : Nat := 0
  deriving Repr, Inhabited

/-! ## Unknown data length (7.2.7) -/

/-- Number of adaptive-template bytes of a generic region data header that precede the
coded data, by the flags byte (7.4.6.2–7.4.6.3; hayro-jbig2's rule): 0 with MMR, 8 for
template 0, 24 for template 0 with the extended template (bit 4), else 2. -/
def unknownAtBytes (flags : Nat) : Nat :=
  if flags % 2 = 1 then 0
  else if flags / 2 % 4 = 0 then (if flags / 16 % 2 = 1 then 24 else 8)
  else 2

/-- The first position `q ≥ start` with `q + 6 ≤ stop` holding the bytes `m0 m1`, if any
(`fuel` bounds the steps; `stop - start + 1` suffices). -/
def scanEnd (d : ByteArray) (stop : Nat) (hs : stop ≤ d.size) (m0 m1 : UInt8) :
    Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, q =>
    if h : q + 6 ≤ stop then
      if d.get q (by omega) == m0 && d.get (q + 1) (by omega) == m1 then some q
      else scanEnd d stop hs m0 m1 fuel (q + 1)
    else none

/-- The data length of an immediate generic region of unknown length whose data part starts
at the reader's position (7.2.7): through the end marker and the 4-byte row count. Errors:
`truncated` (stage of the reader) if the 18 header bytes or the AT bytes are missing;
`truncated` (stage `file`, offset of the data part) if no end marker is found. -/
def unknownLength (r : Reader) : Except Error Nat := do
  let r1 ← r.skip 17
  let (fl, r2) ← r1.u8
  let r3 ← r2.skip (unknownAtBytes fl)
  let (m0, m1) : UInt8 × UInt8 := if fl % 2 = 1 then (0x00, 0x00) else (0xFF, 0xAC)
  match scanEnd r3.data r3.stop r3.stop_le m0 m1 (r3.remaining + 1) r3.pos with
  | some q => pure (q + 6 - r.pos)
  | none => throw (Error.truncated .file r.pos)

/-! ## Reading segments -/

/-- The data length of a segment whose data part starts at the reader's position: the
declared one, or `unknownLength` for the unknown-length value (7.2.7). -/
def dataLengthAt (hd : SegmentHeader) (r : Reader) : Except Error Nat :=
  match hd.dataLength with
  | some n => .ok n
  | none => unknownLength r

/-- Reads the data part of a segment whose header was just read: returns its length and the
reader after it. The length is the declared one or, if unknown, `unknownLength`. -/
def readData (hd : SegmentHeader) (r : Reader) : Except Error (Nat × Reader) := do
  let n ← dataLengthAt hd r
  let r' ← r.skip n
  pure (n, r')

/-- Reads one segment of the sequential or embedded organisation: header, then data. -/
def readSegment (L : Limits) (src : Source) (r : Reader) : Except Error (Segment × Reader) := do
  let (hd, r1) ← parseHeader L r
  let (n, r2) ← readData hd r1
  pure ({ header := hd, source := src, headerStart := r.pos, dataStart := r1.pos,
          dataLen := n }, r2)

/-- The sequential loop (D.1, D.3): reads segments until the end of the input or an
end-of-file segment, appending to `acc`; the count `acc.size + 1` is checked against
`Limits.maxSegments` before each segment. Fuel: `r.remaining + 1` suffices (each segment
takes at least 11 bytes); exhausted fuel is an error (unreachable). -/
def seqLoop (L : Limits) (src : Source) :
    Nat → Reader → Array Segment → Except Error (Array Segment × Reader)
  | 0, r, _ => .error (Error.malformed .file r.pos)
  | fuel + 1, r, acc =>
    if r.atEnd then .ok (acc, r) else
    match L.check .segments (acc.size + 1) .file r.pos with
    | .error e => .error e
    | .ok () =>
      match readSegment L src r with
      | .error e => .error e
      | .ok (s, r') =>
        if s.header.type = .endOfFile then .ok (acc.push s, r')
        else seqLoop L src fuel r' (acc.push s)

/-- The header loop of the random-access organisation (D.2): reads segment headers (with
their offsets) until the end of the input or an end-of-file segment; the count is checked
against `Limits.maxSegments` before each header. Fuel as in `seqLoop`. -/
def headerLoop (L : Limits) :
    Nat → Reader → Array (Nat × SegmentHeader) →
      Except Error (Array (Nat × SegmentHeader) × Reader)
  | 0, r, _ => .error (Error.malformed .file r.pos)
  | fuel + 1, r, acc =>
    if r.atEnd then .ok (acc, r) else
    match L.check .segments (acc.size + 1) .file r.pos with
    | .error e => .error e
    | .ok () =>
      match parseHeader L r with
      | .error e => .error e
      | .ok (hd, r') =>
        if hd.type = .endOfFile then .ok (acc.push (r.pos, hd), r')
        else headerLoop L fuel r' (acc.push (r.pos, hd))

/-- The data loop of the random-access organisation (D.2): reads the data parts of the
given headers, in order. Structural on the list. -/
def dataLoop (src : Source) :
    List (Nat × SegmentHeader) → Reader → Array Segment → Except Error (Array Segment × Reader)
  | [], r, acc => .ok (acc, r)
  | (start, hd) :: rest, r, acc =>
    match readData hd r with
    | .error e => .error e
    | .ok (n, r') =>
      dataLoop src rest r'
        (acc.push { header := hd, source := src, headerStart := start, dataStart := r.pos,
                    dataLen := n })

/-- The segments after the file header, by organisation (D.1, D.2), appended to `acc`. -/
def readOrganised (L : Limits) (org : Organisation) (r : Reader) (acc : Array Segment) :
    Except Error (Array Segment × Reader) :=
  match org with
  | .sequential => seqLoop L .main (r.remaining + 1) r acc
  | .randomAccess =>
    match headerLoop L (r.remaining + 1) r #[] with
    | .error e => .error e
    | .ok (hs, r') => dataLoop .main hs.toList r' acc

/-- Parses a JBIG2 file (sequential or random-access organisation, D.1, D.2): file header,
then its segments. Every segment has source `main`. -/
def parseFile (L : Limits) (data : ByteArray) : Except Error ParsedFile :=
  match parseFileHeader L (Reader.ofByteArray data .file) with
  | .error e => .error e
  | .ok (fh, r) =>
    match readOrganised L fh.organisation r #[] with
    | .error e => .error e
    | .ok (segs, r') => .ok { header := some fh, segments := segs, trailing := r'.remaining }

/-- Parses an embedded stream (D.3, the PDF form): the globals stream first (segments marked
`globals`), then the image stream (`main`); no file header. The segment limit counts both. -/
def parseEmbedded (L : Limits) (inp : Input) : Except Error ParsedFile :=
  let rg := Reader.ofByteArray inp.globals .file
  match seqLoop L .globals (rg.remaining + 1) rg #[] with
  | .error e => .error e
  | .ok (gs, rg') =>
    let rm := Reader.ofByteArray inp.main .file
    match seqLoop L .main (rm.remaining + 1) rm gs with
    | .error e => .error e
    | .ok (segs, rm') =>
      .ok { header := none, segments := segs, trailing := rm'.remaining,
            globalsTrailing := rg'.remaining }

/-! ## Progress, ranges and counts -/

/-- A successful `readPageCount` advances by 4 bytes when the count is known (and the count
is within `Limits.maxPages`), by 0 otherwise. -/
theorem readPageCount_spec {L : Limits} {u : Bool} {r r' : Reader} {pc : Option Nat}
    (h : readPageCount L u r = .ok (pc, r')) :
    Adv r r' (if pc.isSome then 4 else 0) ∧ (∀ n, pc = some n → n ≤ L.maxPages) := by
  unfold readPageCount at h
  cases u
  · simp only [Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i p hp
      split at h
      · cases h
      · rename_i q hc
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨a, b, c, d, -⟩ := Reader.u32_spec hp
        have hcl : _ ≤ L.get .pages := (Limits.check_ok_iff _ _ _ _ _).mp hc
        refine ⟨?_, ?_⟩
        · simp only [Option.isSome_some, ↓reduceIte]; exact ⟨a, b, c, d⟩
        intro n hn; cases hn; exact hcl
  · simp only [↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simp [Adv], by simp⟩

/-- **Size**: a successful `parseFileHeader` advances by exactly `encodedSize` (9 or 13
bytes), keeps buffer, end and stage, and a known page count is within `Limits.maxPages`. -/
theorem parseFileHeader_spec {L : Limits} {r r' : Reader} {fh : FileHeader}
    (h : parseFileHeader L r = .ok (fh, r')) :
    Adv r r' fh.encodedSize ∧ (∀ n, fh.pageCount = some n → n ≤ L.maxPages) := by
  simp only [parseFileHeader, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i p1 h1
    obtain ⟨a1, b1, c1, d1, -⟩ := Reader.u32_spec h1
    split at h
    · cases h
    · rename_i p2 h2
      obtain ⟨a2, b2, c2, d2, -⟩ := Reader.u32_spec h2
      split at h
      · cases h
      · split at h
        · cases h
        · rename_i p3 h3
          obtain ⟨a3, b3, c3, d3, -⟩ := Reader.u8_spec h3
          split at h
          · cases h
          · split at h
            · cases h
            · split at h
              · cases h
              · rename_i p4 h4
                obtain ⟨adv4, hpc⟩ := readPageCount_spec h4
                simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                refine ⟨?_, hpc⟩
                have := Adv.trans (Adv.trans (Adv.trans (⟨a1, b1, c1, d1⟩ : Adv r p1.2 4)
                  ⟨a2, b2, c2, d2⟩) ⟨a3, b3, c3, d3⟩) adv4
                unfold FileHeader.encodedSize
                dsimp only
                generalize p4.1 = pc at this ⊢
                cases pc <;> simpa using this

/-- A successful `readData` advances by exactly the returned length. -/
theorem readData_spec {hd : SegmentHeader} {r r' : Reader} {n : Nat}
    (h : readData hd r = .ok (n, r')) : Adv r r' n := by
  simp only [readData, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i m _
    split at h
    · cases h
    · rename_i r2 h2
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Reader.skip_spec h2

/-- A successful `readSegment` returns a segment of source `src` whose data ends where the
reader now stands, after at least 11 bytes; buffer, end and stage are kept. -/
theorem readSegment_spec {L : Limits} {src : Source} {r r' : Reader} {s : Segment}
    (h : readSegment L src r = .ok (s, r')) :
    s.source = src ∧ s.dataStart + s.dataLen = r'.pos ∧ r.pos + 11 ≤ r'.pos ∧
    r'.stop = r.stop ∧ r'.data = r.data ∧ r'.stage = r.stage := by
  simp only [readSegment, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i p1 h1
    have adv1 := (parseHeader_spec h1).1
    have pr := parseHeader_progress h1
    split at h
    · cases h
    · rename_i p2 h2
      have adv2 := readData_spec h2
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨a1, b1, c1, d1⟩ := adv1
      obtain ⟨a2, b2, c2, d2⟩ := adv2
      refine ⟨rfl, ?_, by omega, b2.trans b1, c2.trans c1, d2.trans d1⟩
      dsimp only; omega

/-- A segment fits its input: its data range lies within the buffer of its source. -/
def Segment.Fits (inp : Input) (s : Segment) : Prop :=
  s.dataStart + s.dataLen ≤ (inp.buffer s.source).size

/-- The sequential loop keeps every segment within its buffer, the reader's buffer and end,
and the segment count within `Limits.maxSegments` (if it was so at the start). -/
theorem seqLoop_spec {L : Limits} {src : Source} {inp : Input} :
    ∀ {fuel : Nat} {r r' : Reader} {acc acc' : Array Segment},
    seqLoop L src fuel r acc = .ok (acc', r') → r.data = inp.buffer src →
    (∀ s ∈ acc, s.Fits inp) → acc.size ≤ L.maxSegments →
    (∀ s ∈ acc', s.Fits inp) ∧ acc'.size ≤ L.maxSegments ∧ r'.data = r.data ∧
    r'.stop = r.stop
  | 0, r, r', acc, acc', h, _, _, _ => by simp [seqLoop] at h
  | fuel + 1, r, r', acc, acc', h, hd, hf, hc => by
    unfold seqLoop at h
    split at h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hf, hc, rfl, rfl⟩
    · split at h
      · cases h
      · rename_i hck
        have hcl : _ ≤ L.get .segments := (Limits.check_ok_iff _ _ _ _ _).mp hck
        split at h
        · cases h
        · rename_i s r1 hs
          obtain ⟨hsrc, he, -, hst, hdt, -⟩ := readSegment_spec hs
          have hfit : s.Fits inp := by
            unfold Segment.Fits; rw [hsrc, ← hd, ← hdt, he]
            exact Nat.le_trans r1.pos_le r1.stop_le
          have hf' : ∀ x ∈ acc.push s, x.Fits inp := by
            intro x hx
            rcases Array.mem_push.mp hx with hx | hx
            · exact hf x hx
            · rw [hx]; exact hfit
          have hc' : (acc.push s).size ≤ L.maxSegments := by
            simp only [Array.size_push]; exact hcl
          split at h
          · simp only [Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨hf', hc', hdt, hst⟩
          · obtain ⟨a, b, c, d⟩ := seqLoop_spec h (hdt.trans hd) hf' hc'
            exact ⟨a, b, c.trans hdt, d.trans hst⟩

/-- The random-access header loop keeps the reader's buffer and end and the header count
within `Limits.maxSegments`. -/
theorem headerLoop_spec {L : Limits} :
    ∀ {fuel : Nat} {r r' : Reader} {acc acc' : Array (Nat × SegmentHeader)},
    headerLoop L fuel r acc = .ok (acc', r') → acc.size ≤ L.maxSegments →
    acc'.size ≤ L.maxSegments ∧ r'.data = r.data ∧ r'.stop = r.stop
  | 0, r, r', acc, acc', h, _ => by simp [headerLoop] at h
  | fuel + 1, r, r', acc, acc', h, hc => by
    unfold headerLoop at h
    split at h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hc, rfl, rfl⟩
    · split at h
      · cases h
      · rename_i hck
        have hcl : _ ≤ L.get .segments := (Limits.check_ok_iff _ _ _ _ _).mp hck
        split at h
        · cases h
        · rename_i hd r1 hs
          obtain ⟨⟨-, hst, hdt, -⟩, -⟩ := parseHeader_spec hs
          have hc' : (acc.push (r.pos, hd)).size ≤ L.maxSegments := by
            simp only [Array.size_push]; exact hcl
          split at h
          · simp only [Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨hc', hdt, hst⟩
          · obtain ⟨b, c, d⟩ := headerLoop_spec h hc'
            exact ⟨b, c.trans hdt, d.trans hst⟩

/-- The random-access data loop keeps every segment within its buffer and adds exactly one
segment per header. -/
theorem dataLoop_spec {src : Source} {inp : Input} :
    ∀ {hs : List (Nat × SegmentHeader)} {r r' : Reader} {acc acc' : Array Segment},
    dataLoop src hs r acc = .ok (acc', r') → r.data = inp.buffer src →
    (∀ s ∈ acc, s.Fits inp) →
    (∀ s ∈ acc', s.Fits inp) ∧ acc'.size = acc.size + hs.length
  | [], r, r', acc, acc', h, _, hf => by
    simp only [dataLoop, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hf, rfl⟩
  | (start, hd0) :: rest, r, r', acc, acc', h, hd, hf => by
    simp only [dataLoop] at h
    split at h
    · cases h
    · rename_i n r1 h1
      obtain ⟨a, b, c, -⟩ := readData_spec h1
      have hfit : Segment.Fits inp
          { header := hd0, source := src, headerStart := start, dataStart := r.pos,
            dataLen := n } := by
        unfold Segment.Fits; dsimp only; rw [← hd, ← c, ← a]
        exact r1.pos_le_size
      generalize ({ header := hd0, source := src, headerStart := start, dataStart := r.pos, dataLen := n } : Segment) = seg at h hfit
      have hf' : ∀ x ∈ acc.push seg, x.Fits inp := by
        intro x hx
        rcases Array.mem_push.mp hx with hx | hx
        · exact hf x hx
        · rw [hx]; exact hfit
      obtain ⟨h2, h3⟩ := dataLoop_spec h (c.trans hd) hf'
      refine ⟨h2, ?_⟩
      rw [h3, Array.size_push]; simp only [List.length_cons]; omega

/-- **Ranges**: every segment returned by `parseFile` lies within the file. -/
theorem parseFile_fits {L : Limits} {data : ByteArray} {pf : ParsedFile}
    (h : parseFile L data = .ok pf) : ∀ s ∈ pf.segments, s.Fits { main := data } := by
  unfold parseFile at h
  split at h
  · cases h
  · rename_i fh r hr
    obtain ⟨⟨-, -, hdt, -⟩, -⟩ := parseFileHeader_spec hr
    split at h
    · cases h
    · rename_i segs r' ho
      simp only [Except.ok.injEq] at h
      subst h
      dsimp only
      have hd : r.data = Input.buffer { main := data } .main := hdt
      unfold readOrganised at ho
      split at ho
      · exact (seqLoop_spec ho hd (by simp) (by simp)).1
      · split at ho
        · cases ho
        · rename_i hs r2 hh
          have := (headerLoop_spec hh (by simp)).2.1
          exact (dataLoop_spec ho (this.trans hd) (by simp)).1

/-- **Count**: `parseFile` returns at most `Limits.maxSegments` segments. -/
theorem parseFile_count {L : Limits} {data : ByteArray} {pf : ParsedFile}
    (h : parseFile L data = .ok pf) : pf.segments.size ≤ L.maxSegments := by
  unfold parseFile at h
  split at h
  · cases h
  · rename_i fh r hr
    obtain ⟨⟨-, -, hdt, -⟩, -⟩ := parseFileHeader_spec hr
    split at h
    · cases h
    · rename_i segs r' ho
      simp only [Except.ok.injEq] at h
      subst h
      dsimp only
      unfold readOrganised at ho
      split at ho
      · exact (seqLoop_spec (inp := { main := data }) ho hdt (by simp) (by simp)).2.1
      · split at ho
        · cases ho
        · rename_i hs r2 hh
          have hb := (headerLoop_spec hh (by simp)).1
          have := (dataLoop_spec (inp := { main := data }) ho
            ((headerLoop_spec hh (by simp)).2.1.trans hdt) (by simp)).2
          have e0 : (#[] : Array Segment).size = 0 := rfl
          simp only [Array.length_toList] at this hb ⊢
          omega

/-- **Ranges and count**: every segment returned by `parseEmbedded` lies within the buffer of
its source, and there are at most `Limits.maxSegments` of them, globals included. -/
theorem parseEmbedded_spec {L : Limits} {inp : Input} {pf : ParsedFile}
    (h : parseEmbedded L inp = .ok pf) :
    (∀ s ∈ pf.segments, s.Fits inp) ∧ pf.segments.size ≤ L.maxSegments := by
  unfold parseEmbedded at h
  dsimp only at h
  split at h
  · cases h
  · rename_i gs rg hg
    obtain ⟨g1, g2, -, -⟩ := seqLoop_spec (inp := inp) hg rfl (by simp) (by simp)
    split at h
    · cases h
    · rename_i segs rm hm
      simp only [Except.ok.injEq] at h
      subst h
      obtain ⟨m1, m2, -, -⟩ := seqLoop_spec (inp := inp) hm rfl g1 g2
      exact ⟨m1, m2⟩

/-- A segment that fits its input has a data reader over exactly its range. -/
theorem dataReader_ok {inp : Input} {s : Segment} (h : s.Fits inp) :
    ∃ r, inp.dataReader s = .ok r ∧ r.pos = s.dataStart ∧
      r.stop = s.dataStart + s.dataLen ∧ r.data = inp.buffer s.source := by
  unfold Segment.Fits at h
  unfold Input.dataReader Reader.skip
  simp only [Reader.ofByteArray, Nat.zero_add]
  rw [dite_eq_left_of_eq_true (eq_true (by omega))]
  simp only [Reader.subReader, Reader.take]
  rw [dite_eq_left_of_eq_true (eq_true (by omega))]
  exact ⟨_, rfl, rfl, rfl, rfl⟩

end JBIG2
