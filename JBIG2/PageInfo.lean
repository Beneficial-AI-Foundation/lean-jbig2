import JBIG2.Region

/-!
# Page information and the small control segments (Plan.md §3, §5.2; task 1.4)

Typed records and parsers for the data parts of the segment types that carry no coded data:

* **Page information** (type 48, T.88 7.4.8, 19 bytes): page bitmap width and height (height
  `0xFFFFFFFF` = unknown, 7.4.8.2), X and Y resolution (pixels per metre, 0 = unknown), page
  segment flags (7.4.8.5) and page striping information (7.4.8.6).
* **End of page** (type 49, 7.4.9) and **end of file** (type 51, 7.4.11): empty data.
* **End of stripe** (type 50, 7.4.10): one 4-byte end row.
* **Profiles** (type 52, 7.4.12): a 4-byte count and that many 4-byte profile numbers,
  parsed and kept (the decoder does not act on them; jbig2dec only logs them).
* **Extension** (type 62, 7.4.14): a 4-byte extension type, then type-specific data. The
  data are skipped; the comment types of 7.4.15 (`0x20000000` single-byte, `0x20000002`
  multi-byte coded comment) are recognised and skipped without validating their string
  pairs (as jbig2dec; SerenityOS validates them); any other type with the "necessary" bit
  (bit 31) set is `unsupported`, otherwise skipped and kept as its raw type.

Every parser works on a `Reader` over one segment's data bytes (`Reader.take` of the segment
data range, task 1.3) and returns the record and the advanced reader, in the round-trip
friendly style of `JBIG2/Bytes.lean` (fields read in order with `u8`/`u16`/`u32`, so task 1.7
proves `parse (serialise x) = x` with `rd_u8`/`rd_u16`/`rd_u32`). Every error carries the
reader's `stage`; the caller chooses `.segment` (default) or `.page`.

## Decisions (strict decoder; recorded for `docs/standard.md` and the ledger)

* **Exact lengths.** Page information must be exactly 19 bytes, end of stripe exactly 4, end
  of page and end of file exactly 0, profiles exactly `4 + 4 × count`: trailing bytes are
  `malformed` (`a` = bytes left; SerenityOS is equally strict; jbig2dec warns about extra page
  information data and ignores data of end of page/file and trailing profile bytes).
* **Page flag bit 7** ("page might contain coloured segments", Amd 3) is `unsupported` on its
  own, as in jbig2dec: without the text we cannot tell how the flag changes page semantics
  (default pixel, combination), so a bilevel result would be a guess. The flag is therefore
  not a field of `PageFlags`. Actual colour content (`COLEXTFLAG`, type 54) is rejected where it
  appears as well. Revisit when the T.88 text is available.
* **All other page flag bits are defined** (bits 0–6), so page flags have no reserved bits.
  The default combination operator (bits 3–4) is OR, AND, XOR or XNOR (never REPLACE).
* **Unknown height without striping** (height `0xFFFFFFFF`, striped bit 0) is `malformed`
  (7.4.8.6 "the page is striped bit must be 1", quoted by SerenityOS; jbig2dec instead
  assumes striping with maximum stripe size `0x7FFF`).
* **Limits** (Plan.md §3 rule 3): width ≤ `maxPageSide`; for a known height also height ≤
  `maxPageSide` and width × height ≤ `maxPageArea` (`checkBitmapSize`). For an unknown height
  only the width is checked here: the height and area are not known until the end-of-stripe
  segments arrive, and page make-up (tasks 3.9, 7.2) checks the area as the page grows,
  before it allocates. The maximum stripe size is not used as a stand-in height: a page that
  ends up smaller must not be refused.
* **Extension bits**: bit 31 "necessary", bit 30 "dependent", bit 29 "reserved" as named by
  jbig2dec `jbig2_parse_extension_segment` (jbig2dec warns when necessary is set but bit 29 is
  not; we accept it). Extension data shorter than 4 bytes is `truncated`.
* End-of-stripe row ordering, the stripe size bound and the page association rules are
  page make-up and structure rules (tasks 1.6, 3.9, 7.2), not parse rules.

Error details: page flags with bit 7 → `unsupported`, offset of the flags byte, `a` = flags
byte; unknown height without striping → `malformed`, offset of the striping field, `a` = the
striping field, `b` = 1; necessary unknown extension → `unsupported`, offset of the type
field, `a` = the type; profile count larger than the data → `truncated` (`a` = 4 × count,
`b` = bytes left).

**Source caveat.** No text of T.88 has been read in this project (`docs/standard.md` §1).
Layouts and clause numbers come from SerenityOS `JBIG2Loader.cpp`/`JBIG2Shared.h`, jbig2dec
`jbig2_page.c`/`jbig2_segment.c` and hayro-jbig2 `page_info.rs` at the commits pinned in
`docs/standard.md` §1.2. Re-check against the text when it is available.
-/

namespace JBIG2

namespace CombOp

/-- The page default combination operator from its 2-bit code (T.88 7.4.8.5 bits 3–4:
0 OR, 1 AND, 2 XOR, 3 XNOR); only `n % 4` is used. -/
def ofNat4 (n : Nat) : CombOp :=
  match n % 4 with
  | 0 => .or
  | 1 => .and
  | 2 => .xor
  | _ => .xnor

/-- `ofNat4` inverts `toNat` on the four operators other than REPLACE. -/
theorem ofNat4_toNat (c : CombOp) (h : c ≠ .replace) : ofNat4 c.toNat = c := by
  cases c <;> first | rfl | exact absurd rfl h

/-- `ofNat4` never yields REPLACE. -/
theorem ofNat4_ne_replace (n : Nat) : ofNat4 n ≠ .replace := by
  unfold ofNat4; split <;> simp

end CombOp

/-! ## Page information (7.4.8) -/

/-- The page bitmap height meaning "unknown" (T.88 7.4.8.2): the page is striped and its
height is fixed by its end-of-stripe segments. -/
def unknownPageHeight : Nat := 0xFFFFFFFF

/-- Page segment flags (T.88 7.4.8.5), bit 7 excluded (see the module doc). -/
structure PageFlags where
  /-- Bit 0: page is eventually lossless. -/
  lossless : Bool
  /-- Bit 1: page might contain refinements. -/
  refinements : Bool
  /-- Bit 2: page default pixel value. -/
  defaultPixel : Bool
  /-- Bits 3–4: page default combination operator (never REPLACE). -/
  defaultOp : CombOp
  /-- Bit 5: page requires auxiliary buffers. -/
  auxBuffers : Bool
  /-- Bit 6: page combination operator overridden (direct region segments may use another
  operator than `defaultOp`). -/
  opOverride : Bool
  deriving Repr, DecidableEq, Inhabited

/-- Decodes the page segment flags byte `f < 256` read at absolute `offset`; bit 7 is
`unsupported`. -/
def decodePageFlags (stage : Stage) (offset f : Nat) : Except Error PageFlags :=
  if f / 128 ≠ 0 then .error (Error.unsupported stage offset f)
  else .ok
    { lossless := f % 2 = 1
      refinements := f / 2 % 2 = 1
      defaultPixel := f / 4 % 2 = 1
      defaultOp := CombOp.ofNat4 (f / 8)
      auxBuffers := f / 32 % 2 = 1
      opOverride := f / 64 % 2 = 1 }

/-- Page information (T.88 7.4.8). Values are the raw fields. -/
structure PageInfo where
  /-- Page bitmap width. -/
  width : Nat
  /-- Page bitmap height; `unknownPageHeight` (`0xFFFFFFFF`) means unknown. -/
  height : Nat
  /-- Page X resolution in pixels per metre (0 = unknown). -/
  xRes : Nat
  /-- Page Y resolution in pixels per metre (0 = unknown). -/
  yRes : Nat
  /-- Page segment flags. -/
  flags : PageFlags
  /-- Striping information bit 15: page is striped. -/
  striped : Bool
  /-- Striping information bits 0–14: maximum stripe size. -/
  maxStripe : Nat
  deriving Repr, DecidableEq, Inhabited

/-- The page height, if known. -/
def PageInfo.height? (p : PageInfo) : Option Nat :=
  if p.height = unknownPageHeight then none else some p.height

/-- Fails with `malformed` (offset = position, `a` = bytes left) unless the reader is at its
end: used by the parsers of fixed-length segment data. -/
def expectEnd (r : Reader) : Except Error Unit :=
  if r.atEnd then .ok () else .error (Error.malformed r.stage r.pos r.remaining)

/-- The `Limits` check of a page (see the module doc): the width, and for a known height the
height and area (`checkBitmapSize`). -/
def checkPageSize (L : Limits) (w h : Nat) (stage : Stage) (offset : Nat) :
    Except Error Unit :=
  if h = unknownPageHeight then L.check .pageSide w stage offset
  else checkBitmapSize L w h stage offset

/-- Parses a page information segment's data (T.88 7.4.8): exactly 19 bytes. Checks the
page size against `L` (errors at the offset of the segment data). -/
def parsePageInfo (L : Limits) (r : Reader) : Except Error (PageInfo × Reader) := do
  let start := r.pos
  let (width, r) ← r.u32
  let (height, r) ← r.u32
  let (xRes, r) ← r.u32
  let (yRes, r) ← r.u32
  let (f, r1) ← r.u8
  let flags ← decodePageFlags r.stage r.pos f
  let (s, r2) ← r1.u16
  if height = unknownPageHeight ∧ s < 32768 then
    throw (Error.malformed r1.stage r1.pos s 1)
  expectEnd r2
  checkPageSize L width height r2.stage start
  pure ({ width, height, xRes, yRes, flags, striped := 32768 ≤ s, maxStripe := s % 32768 }, r2)

/-! ## End of stripe, end of page, end of file (7.4.9–7.4.11) -/

/-- End of stripe (T.88 7.4.10): the Y coordinate of the stripe's end row. -/
structure EndOfStripe where
  /-- The end row (raw 32-bit value). -/
  endRow : Nat
  deriving Repr, DecidableEq, Inhabited

/-- Parses an end-of-stripe segment's data: exactly 4 bytes. -/
def parseEndOfStripe (r : Reader) : Except Error (EndOfStripe × Reader) := do
  let (endRow, r) ← r.u32
  expectEnd r
  pure ({ endRow }, r)

/-- Parses an end-of-page segment's data (T.88 7.4.9): must be empty. -/
def parseEndOfPage (r : Reader) : Except Error (Unit × Reader) := do
  expectEnd r
  pure ((), r)

/-- Parses an end-of-file segment's data (T.88 7.4.11): must be empty. -/
def parseEndOfFile (r : Reader) : Except Error (Unit × Reader) := do
  expectEnd r
  pure ((), r)

/-! ## Profiles (7.4.12) -/

/-- A profiles segment (T.88 7.4.12): the profile numbers, kept raw (jbig2dec knows 1–5). -/
structure Profiles where
  /-- The profile numbers, in stream order. -/
  profiles : List Nat
  deriving Repr, DecidableEq, Inhabited

-- The original recursion describes the result in stream order, including
-- the exact error returned by the first failed read.
private noncomputable def readU32sRef (r : Reader) : Nat → Except Error (List Nat × Reader)
  | 0 => .ok ([], r)
  | n + 1 => do
    let (v, r) ← r.u32
    let (vs, r) ← readU32sRef r n
    pure (v :: vs, r)

-- Keep the values already read in reverse order. Both the count loop and
-- the final List.reverse run in constant stack space.
private def readU32sRev (r : Reader) (acc : List Nat) : Nat → Except Error (List Nat × Reader)
  | 0 => .ok (acc.reverse, r)
  | n + 1 =>
    match r.u32 with
    | .error e => .error e
    | .ok (v, r') => readU32sRev r' (v :: acc) n

/-- Reads `n` big-endian 32-bit values in stream order using a tail-recursive loop. -/
def readU32s (r : Reader) (n : Nat) : Except Error (List Nat × Reader) :=
  readU32sRev r [] n

private theorem readU32sRev_eq (r : Reader) (acc : List Nat) (n : Nat) :
    readU32sRev r acc n = match readU32sRef r n with
      | .error e => .error e
      | .ok (vs, r') => .ok (acc.reverse ++ vs, r') := by
  induction n generalizing r acc with
  | zero => simp [readU32sRev, readU32sRef]
  | succ n ih =>
    simp only [readU32sRev, readU32sRef, bind, Except.bind, pure, Except.pure]
    cases r.u32 with
    | error => rfl
    | ok p =>
      obtain ⟨v, r'⟩ := p
      simp only [ih, List.reverse_cons, List.append_assoc, List.singleton_append]
      cases readU32sRef r' n <;> rfl

private theorem readU32s_eq_ref (r : Reader) (n : Nat) :
    readU32s r n = readU32sRef r n := by
  rw [readU32s, readU32sRev_eq]
  cases readU32sRef r n <;> rfl

/-- Parses a profiles segment's data: a 4-byte count `n`, then exactly `n` 4-byte profile
numbers. The count is checked against the bytes left before anything is read or built
(Plan.md §3 rule 3): fewer bytes → `truncated`, more → `malformed`. -/
def parseProfiles (r : Reader) : Except Error (Profiles × Reader) := do
  let (n, r) ← r.u32
  if r.remaining < 4 * n then throw (r.truncErr (4 * n))
  if r.remaining ≠ 4 * n then throw (Error.malformed r.stage (r.pos + 4 * n) r.remaining (4 * n))
  let (profiles, r) ← readU32s r n
  pure ({ profiles }, r)

/-! ## Extension (7.4.14, 7.4.15) -/

/-- Extension type of a single-byte coded comment (T.88 7.4.15.1). -/
def extSingleByteComment : Nat := 0x20000000

/-- Extension type of a multi-byte coded comment (T.88 7.4.15.2). -/
def extMultiByteComment : Nat := 0x20000002

/-- An extension segment (T.88 7.4.14): its raw 32-bit type; the data are skipped. -/
structure Extension where
  /-- The extension type, raw. -/
  type : Nat
  deriving Repr, DecidableEq, Inhabited

namespace Extension

/-- Bit 31 of the type: the extension is necessary to decode the page. -/
def necessary (e : Extension) : Bool := e.type / 2147483648 % 2 = 1

/-- Bit 30 of the type: the extension is dependent (meaningful to encoders only). -/
def dependent (e : Extension) : Bool := e.type / 1073741824 % 2 = 1

/-- Whether the type is one this decoder knows (the two comment types of 7.4.15). -/
def known (e : Extension) : Bool :=
  e.type = extSingleByteComment || e.type = extMultiByteComment

end Extension

/-- Parses an extension segment's data: the 4-byte type, then skips the rest. A type that is
neither known nor optional (necessary bit set) is `unsupported`. -/
def parseExtension (r : Reader) : Except Error (Extension × Reader) := do
  let start := r.pos
  let (type, r) ← r.u32
  let e : Extension := { type }
  if e.known || !e.necessary then
    let r' ← r.skip r.remaining
    pure (e, r')
  else throw (Error.unsupported r.stage start type)

/-! ## Progress -/

/-- `expectEnd` succeeds exactly at the end of the reader. -/
theorem expectEnd_ok_iff (r : Reader) : expectEnd r = .ok () ↔ r.atEnd = true := by
  unfold expectEnd; by_cases h : r.atEnd = true <;> simp [h]

/-- A successful `parsePageInfo` consumes exactly 19 bytes, leaves the reader at its end and
keeps buffer, end and stage. -/
theorem parsePageInfo_spec {L : Limits} {r r' : Reader} {p : PageInfo}
    (h : parsePageInfo L r = .ok (p, r')) :
    r'.pos = r.pos + 19 ∧ r'.atEnd = true ∧ r'.stop = r.stop ∧ r'.data = r.data ∧
    r'.stage = r.stage := by
  simp only [parsePageInfo, bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at h
  split at h; · cases h
  rename_i p1 h1; obtain ⟨w, r1⟩ := p1
  split at h; · cases h
  rename_i p2 h2; obtain ⟨hh, r2⟩ := p2
  split at h; · cases h
  rename_i p3 h3; obtain ⟨x, r3⟩ := p3
  split at h; · cases h
  rename_i p4 h4; obtain ⟨y, r4⟩ := p4
  split at h; · cases h
  rename_i p5 h5; obtain ⟨f, r5⟩ := p5
  split at h; · cases h
  split at h; · cases h
  rename_i p6 h6; obtain ⟨s, r6⟩ := p6
  split at h; · cases h
  split at h; · cases h
  rename_i he
  split at h; · cases h
  cases h
  obtain ⟨a1, b1, c1, d1, -⟩ := Reader.u32_spec h1
  obtain ⟨a2, b2, c2, d2, -⟩ := Reader.u32_spec h2
  obtain ⟨a3, b3, c3, d3, -⟩ := Reader.u32_spec h3
  obtain ⟨a4, b4, c4, d4, -⟩ := Reader.u32_spec h4
  obtain ⟨a5, b5, c5, d5, -⟩ := Reader.u8_spec h5
  obtain ⟨a6, b6, c6, d6, -⟩ := Reader.u16_spec h6
  dsimp only at *
  have hend : r6.atEnd = true := by
    unfold expectEnd at he; split at he
    · assumption
    · cases he
  refine ⟨by omega, hend, by rw [b6, b5, b4, b3, b2, b1], by rw [c6, c5, c4, c3, c2, c1],
    by rw [d6, d5, d4, d3, d2, d1]⟩

/-- A successful `parseEndOfStripe` consumes exactly 4 bytes, leaves the reader at its end and
keeps buffer, end and stage; the end row is a 32-bit value. -/
theorem parseEndOfStripe_spec {r r' : Reader} {e : EndOfStripe}
    (h : parseEndOfStripe r = .ok (e, r')) :
    r'.pos = r.pos + 4 ∧ r'.atEnd = true ∧ r'.stop = r.stop ∧ r'.data = r.data ∧
    r'.stage = r.stage ∧ e.endRow < 4294967296 := by
  simp only [parseEndOfStripe, bind, Except.bind, pure, Except.pure] at h
  split at h; · cases h
  rename_i p1 h1; obtain ⟨v, r1⟩ := p1
  split at h; · cases h
  rename_i he
  cases h
  obtain ⟨a1, b1, c1, d1, e1⟩ := Reader.u32_spec h1
  exact ⟨a1, (expectEnd_ok_iff _).mp he, b1, c1, d1, e1⟩

/-- A successful `parseEndOfPage` consumes nothing and the reader is at its end. -/
theorem parseEndOfPage_spec {r r' : Reader} {u : Unit} (h : parseEndOfPage r = .ok (u, r')) :
    r' = r ∧ r.atEnd = true := by
  simp only [parseEndOfPage, bind, Except.bind, pure, Except.pure] at h
  split at h; · cases h
  rename_i he
  cases h
  exact ⟨rfl, (expectEnd_ok_iff _).mp he⟩

/-- A successful `parseEndOfFile` consumes nothing and the reader is at its end. -/
theorem parseEndOfFile_spec {r r' : Reader} {u : Unit} (h : parseEndOfFile r = .ok (u, r')) :
    r' = r ∧ r.atEnd = true := by
  simp only [parseEndOfFile, bind, Except.bind, pure, Except.pure] at h
  split at h; · cases h
  rename_i he
  cases h
  exact ⟨rfl, (expectEnd_ok_iff _).mp he⟩

private theorem readU32sRef_spec : ∀ (n : Nat) {r r' : Reader} {vs : List Nat},
    readU32sRef r n = .ok (vs, r') →
    vs.length = n ∧ (∀ v ∈ vs, v < 4294967296) ∧ r'.pos = r.pos + 4 * n ∧
      r'.stop = r.stop ∧ r'.data = r.data ∧ r'.stage = r.stage
  | 0, r, r', vs, h => by
    simp only [readU32sRef, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | n + 1, r, r', vs, h => by
    simp only [readU32sRef, bind, Except.bind, pure, Except.pure] at h
    split at h; · cases h
    rename_i p1 h1; obtain ⟨v, r1⟩ := p1
    split at h; · cases h
    rename_i p2 h2; obtain ⟨ws, r2⟩ := p2
    cases h
    obtain ⟨a1, b1, c1, d1, e1⟩ := Reader.u32_spec h1
    obtain ⟨l2, v2, a2, b2, c2, d2⟩ := readU32sRef_spec n h2
    dsimp only at *
    refine ⟨by simp [l2], ?_, by omega, by rw [b2, b1], by rw [c2, c1], by rw [d2, d1]⟩
    intro u hu
    simp only [List.mem_cons] at hu
    rcases hu with rfl | hu
    · exact e1
    · exact v2 u hu

/-- A successful `readU32s r n` reads exactly `n` values, each below 2³², advancing by `4 n`
and keeping buffer, end and stage. -/
theorem readU32s_spec : ∀ (n : Nat) {r r' : Reader} {vs : List Nat},
    readU32s r n = .ok (vs, r') →
    vs.length = n ∧ (∀ v ∈ vs, v < 4294967296) ∧ r'.pos = r.pos + 4 * n ∧
      r'.stop = r.stop ∧ r'.data = r.data ∧ r'.stage = r.stage := by
  intro n r r' vs h
  rw [readU32s_eq_ref] at h
  exact readU32sRef_spec n h

/-- A successful `parseProfiles` consumes `4 + 4 × count` bytes, all that is left; keeps buffer,
end and stage; every profile number is a 32-bit value. -/
theorem parseProfiles_spec {r r' : Reader} {p : Profiles}
    (h : parseProfiles r = .ok (p, r')) :
    r'.pos = r.pos + 4 + 4 * p.profiles.length ∧ r'.atEnd = true ∧ r'.stop = r.stop ∧
      r'.data = r.data ∧ r'.stage = r.stage ∧ (∀ v ∈ p.profiles, v < 4294967296) := by
  simp only [parseProfiles, bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at h
  split at h; · cases h
  rename_i p1 h1; obtain ⟨n, r1⟩ := p1
  split at h; · cases h
  rename_i hlt
  split at h; · cases h
  rename_i hne
  split at h; · cases h
  rename_i p2 h2; obtain ⟨ps, r2⟩ := p2
  cases h
  obtain ⟨a1, b1, c1, d1, -⟩ := Reader.u32_spec h1
  obtain ⟨l2, v2, a2, b2, c2, d2⟩ := readU32s_spec n h2
  dsimp only at *
  have hst := r1.pos_le
  simp only [Reader.remaining] at hlt hne
  refine ⟨by rw [l2]; omega, ?_, by rw [b2, b1], by rw [c2, c1], by rw [d2, d1], v2⟩
  simp only [Reader.atEnd, decide_eq_true_eq]
  omega

/-- A successful `parseExtension` consumes everything left (at least the 4-byte type) and
keeps buffer, end and stage; the type is a 32-bit value that is known or not necessary. -/
theorem parseExtension_spec {r r' : Reader} {e : Extension}
    (h : parseExtension r = .ok (e, r')) :
    r'.pos = r.stop ∧ r.pos + 4 ≤ r'.pos ∧ r'.stop = r.stop ∧ r'.data = r.data ∧
      r'.stage = r.stage ∧ e.type < 4294967296 ∧ (e.known || !e.necessary) = true := by
  simp only [parseExtension, bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at h
  split at h; · cases h
  rename_i p1 h1; obtain ⟨t, r1⟩ := p1
  split at h
  · rename_i hk
    split at h; · cases h
    rename_i r2 h2
    cases h
    obtain ⟨a1, b1, c1, d1, e1⟩ := Reader.u32_spec h1
    obtain ⟨a2, b2, c2, d2⟩ := Reader.skip_spec h2
    dsimp only at *
    have := r1.pos_le
    simp only [Reader.remaining] at a2
    refine ⟨by omega, by omega, by rw [b2, b1], by rw [c2, c1], by rw [d2, d1], e1, hk⟩
  · cases h

end JBIG2
