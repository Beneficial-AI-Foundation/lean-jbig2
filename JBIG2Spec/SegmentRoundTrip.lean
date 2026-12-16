import JBIG2Encode.Segment

/-!
# Round trips `parse (serialise x) = x`: segment headers, file header, page information

Plan.md §4 (S-properties; milestone M1's "parse ∘ serialise round trip proved for segment
headers and the fixed-layout data headers", this file proving the segment-header half), §5.1,
§5.3; T.88 7.2 (segment header), D.4 (file header), 7.4.8 (page information), 7.4.9–7.4.11
(end of page, end of stripe, end of file); task 1.7a.

For every record that satisfies the well-formedness predicate of `JBIG2Encode/Segment.lean`
and the limit condition its parser checks, the parser applied to the reference serialiser's
bytes returns exactly that record:

* `parseHeader_rd` / `parseHeader_serialise` — segment headers (`SegmentHeader.WF`,
  reference count ≤ `Limits.maxReferredSegments`), followed by any bytes `l`; the reader is
  left holding exactly `l`.
* `parseFileHeader_rd` / `parseFileHeader_serialise` — file headers (page count a 32-bit
  value ≤ `Limits.maxPages`), followed by any bytes.
* `parsePageInfo_rd` / `parsePageInfo_serialise` — page information (`PageInfo.WF`, page
  size within `Limits`), on exactly its 19 bytes (the parser refuses trailing bytes).
* `parseEndOfStripe_rd`, `parseEndOfPage_rd`, `parseEndOfFile_rd` — the control segments.

Proof method (jpeg2000-lean@e8114f5 `Spec/MarkerRoundTrip.lean`; progress.md Gotchas): the
predicate `Rd r l` of `JBIG2/Bytes.lean` and its lemmas `rd_u8`/`rd_u16`/`rd_u32`, one lemma
per field reader of the parser (`rd_readCount`, `rd_readRefs`, `rd_readRetention`,
`rd_readPage`), and a closing `simp` over the parser's `do` block. Only one direction is
proved (well-formed ⇒ parse ∘ serialise = id).

A `#guard` section at the end re-serialises the file header, the first four segment headers
and the page information of `annex-h.jbig2` (bytes inline) and compares with the original
bytes.
-/

namespace JBIG2.Spec.SegmentRoundTrip

open JBIG2 JBIG2.Encode

/-! ## Retention bits, references, page association, count field -/


/-- Packing 8 bits with `bitsByte` and unpacking with `bitsLSB` gives them back. -/
theorem bitsLSB_bitsByte {bs : List Bool} (h : bs.length = 8) : bitsLSB (bitsByte bs) = bs := by
  match bs, h with
  | [b0, b1, b2, b3, b4, b5, b6, b7], _ =>
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;>
      cases b7 <;> rfl

/-- `bitsByte` of `n` bits is below `2ⁿ`. -/
theorem bitsByte_lt : ∀ bs : List Bool, bitsByte bs < 2 ^ bs.length
  | [] => by simp [bitsByte]
  | b :: bs => by
    have := bitsByte_lt bs
    simp only [bitsByte, List.length_cons, Nat.pow_succ]
    cases b <;> simp <;> omega

/-- The low 5 bits of `c · 32 + x` are those of `x`. -/
theorem take5_bitsLSB (c x : Nat) :
    (bitsLSB (c * 32 + x)).take 5 = (bitsLSB x).take 5 := by
  simp only [bitsLSB, List.take_succ_cons, List.take_zero]
  have e0 : (c * 32 + x) % 2 = x % 2 := by omega
  have e1 : (c * 32 + x) / 2 % 2 = x / 2 % 2 := by omega
  have e2 : (c * 32 + x) / 4 % 2 = x / 4 % 2 := by omega
  have e3 : (c * 32 + x) / 8 % 2 = x / 8 % 2 := by omega
  have e4 : (c * 32 + x) / 16 % 2 = x / 16 % 2 := by omega
  rw [e0, e1, e2, e3, e4]

/-- Packing 5 bits and unpacking the low 5 bits gives them back (short-form retention). -/
theorem take5_bitsLSB_bitsByte {bs : List Bool} (h : bs.length = 5) :
    (bitsLSB (bitsByte bs)).take 5 = bs := by
  match bs, h with
  | [b0, b1, b2, b3, b4], _ =>
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> rfl

/-- `readRetention k` reads back the `8 k` retention bits written by `serRetention k`. -/
theorem rd_readRetention : ∀ (k : Nat) {bs : List Bool} {r : Reader} {l : List UInt8},
    bs.length = 8 * k → Rd r (serRetention k bs ++ l) →
    ∃ r', readRetention k r = .ok (bs, r') ∧ Rd r' l
  | 0, bs, r, l, hb, h => by
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    exact ⟨r, rfl, by simpa [serRetention] using h⟩
  | k + 1, bs, r, l, hb, h => by
    simp only [serRetention, List.cons_append] at h
    obtain ⟨r1, h1, k1⟩ := rd_u8 h
    obtain ⟨r2, h2, k2⟩ := rd_readRetention k (bs := bs.drop 8) (by simp; omega) k1
    refine ⟨r2, ?_, k2⟩
    have hl := bitsByte_lt (bs.take 8)
    have h8 : (bs.take 8).length = 8 := by simp; omega
    rw [h8] at hl
    simp only [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (show bitsByte (bs.take 8) < 256 by simpa using hl)] at h1
    simp [readRetention, bind, Except.bind, h1, h2, pure, Except.pure, bitsLSB_bitsByte h8]

/-- `readRefNum` reads back one referred-to number written by `serRefNum`, if it fits the width. -/
theorem rd_readRefNum {number v : Nat} {r : Reader} {l : List UInt8}
    (hv : v < 256 ^ refWidth number) (h : Rd r (serRefNum number v ++ l)) :
    ∃ r', readRefNum number r = .ok (v, r') ∧ Rd r' l := by
  unfold serRefNum at h; unfold readRefNum; unfold refWidth at hv
  split
  · rename_i h1
    simp only [h1, ↓reduceIte, List.cons_append, List.nil_append] at h hv
    obtain ⟨r1, e, k⟩ := rd_u8 h
    refine ⟨r1, ?_, k⟩
    simpa [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (show v < 256 by simpa using hv)] using e
  · rename_i h1
    simp only [h1, ↓reduceIte] at h hv
    split
    · rename_i h2
      simp only [h2, ↓reduceIte] at h hv
      exact rd_u16 (by simpa using hv) h
    · rename_i h2
      simp only [h2, ↓reduceIte] at h hv
      exact rd_u32 (by simpa using hv) h

/-- `readRefs` reads back the referred-to numbers written by `serRefs`. -/
theorem rd_readRefs (number : Nat) : ∀ (vs : List Nat) {r : Reader} {l : List UInt8},
    (∀ v ∈ vs, v < 256 ^ refWidth number) → Rd r (serRefs number vs ++ l) →
    ∃ r', readRefs number vs.length r = .ok (vs, r') ∧ Rd r' l
  | [], r, l, _, h => ⟨r, rfl, by simpa [serRefs] using h⟩
  | v :: vs, r, l, hw, h => by
    simp only [serRefs, List.append_assoc] at h
    obtain ⟨r1, e1, k1⟩ := rd_readRefNum (hw v (by simp)) h
    obtain ⟨r2, e2, k2⟩ := rd_readRefs number vs (fun w hw' => hw w (by simp [hw'])) k1
    exact ⟨r2, by simp [readRefs, bind, Except.bind, e1, e2, pure, Except.pure], k2⟩

/-- `readPage` reads back the page association written by `serPage`. -/
theorem rd_readPage {long : Bool} {page : Nat} {r : Reader} {l : List UInt8}
    (hs : long = false → page < 256) (hl : page < 4294967296)
    (h : Rd r (serPage long page ++ l)) :
    ∃ r', readPage long r = .ok (page, r') ∧ Rd r' l := by
  cases long
  · simp only [serPage, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append] at h
    obtain ⟨r1, e, k⟩ := rd_u8 h
    refine ⟨r1, ?_, k⟩
    simpa [readPage, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (hs rfl)] using e
  · simp only [serPage, ↓reduceIte] at h
    simpa [readPage] using rd_u32 hl h

/-- `readCount` reads back the count-and-retention field written by `countField`, for a
well-formed header whose reference count is within the limit: the form, the count and
every retention bit. -/
theorem rd_readCount {L : Limits} {hd : SegmentHeader} {r : Reader} {l : List UInt8}
    (hw : SegmentHeader.WF hd) (hL : SegmentHeader.WithinLimits L hd)
    (h : Rd r (SegmentHeader.countField hd ++ l)) :
    ∃ r', readCount L r = .ok ((hd.longForm, hd.referred.length, hd.retention), r') ∧ Rd r' l := by
  unfold SegmentHeader.countField at h
  unfold SegmentHeader.WithinLimits at hL
  generalize hc : hd.referred.length = c at h hL
  cases hlf : hd.longForm
  · obtain ⟨hc4, hr5⟩ := hw.short hlf
    rw [hc] at hc4
    simp only [hlf, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append] at h
    obtain ⟨r1, e, k⟩ := rd_u8 h
    have hx := bitsByte_lt hd.retention
    rw [hr5] at hx
    have hx' : bitsByte hd.retention < 32 := by simpa using hx
    have hb : (UInt8.ofNat (c * 32 + bitsByte hd.retention)).toNat = c * 32 + bitsByte hd.retention := by
      simp only [UInt8.toNat_ofNat']; omega
    rw [hb] at e
    refine ⟨r1, ?_, k⟩
    have q1 : (c * 32 + bitsByte hd.retention) / 32 = c := by omega
    have q2 : ¬ (c / 1 = 7) := by omega
    simp only [readCount, bind, Except.bind, e, q1, pure, Except.pure,
      take5_bitsLSB, take5_bitsLSB_bitsByte hr5]
    have n7 : ¬ c = 7 := by omega
    simp only [n7, hc4, ↓reduceIte]
    simp [Limits.check, Limits.get, hL]
  · obtain ⟨hc29, hrl⟩ := hw.long hlf
    rw [hc] at hc29 hrl
    simp only [hlf, ↓reduceIte, List.cons_append, List.nil_append, List.append_assoc] at h
    obtain ⟨r1, e1, k1⟩ := rd_u8 h
    obtain ⟨r2, e2, k2⟩ := rd_u8 k1
    obtain ⟨r3, e3, k3⟩ := rd_u16 (v := c % 65536) (by omega) k2
    obtain ⟨r4, e4, k4⟩ := rd_readRetention ((c + 8) / 8) hrl k3
    have b1 : (UInt8.ofNat (224 + c / 16777216)).toNat = 224 + c / 16777216 := by
      simp only [UInt8.toNat_ofNat']; omega
    have b2 : (UInt8.ofNat (c / 65536)).toNat = c / 65536 % 256 := by
      simp only [UInt8.toNat_ofNat']
    rw [b1] at e1; rw [b2] at e2
    have q1 : (224 + c / 16777216) / 32 = 7 := by omega
    have q2 : longCount (224 + c / 16777216) (c / 65536 % 256) (c % 65536) = c := by
      unfold longCount; omega
    refine ⟨r4, ?_, k4⟩
    simp only [readCount, bind, Except.bind, e1, e2, e3, q1, q2, ↓reduceIte]
    have e4' : readRetention (c / 8 + 1) r3 = .ok (hd.retention, r4) := by
      rw [show c / 8 + 1 = (c + 8) / 8 by omega]; exact e4
    simp [Limits.check, Limits.get, hL, e4', pure, Except.pure]


/-- The flags byte `flagsByte` decodes to the type number, the page-association width bit and
the deferred non-retain bit, and fits a byte. -/
theorem flags_decode {t : SegmentType} {pal dnr : Bool} (ht : t.toCode < 64) :
    (t.toCode + 64 * pal.toNat + 128 * dnr.toNat) % 64 = t.toCode ∧
    decide ((t.toCode + 64 * pal.toNat + 128 * dnr.toNat) / 64 % 2 = 1) = pal ∧
    decide ((t.toCode + 64 * pal.toNat + 128 * dnr.toNat) / 128 % 2 = 1) = dnr ∧
    t.toCode + 64 * pal.toNat + 128 * dnr.toNat < 256 := by
  cases pal <;> cases dnr <;> simp <;> omega

/-- **Segment header round trip (T.88 7.2), reader form.** For a well-formed header `hd`
whose reference count is within `L.maxReferredSegments`, a reader holding
`serialiseHeader hd` followed by any bytes `l` parses back to exactly `hd`, and the returned
reader holds exactly `l` (it stands at the segment data). -/
theorem parseHeader_rd {L : Limits} {hd : SegmentHeader} {r : Reader} {l : List UInt8}
    (hw : SegmentHeader.WF hd) (hL : SegmentHeader.WithinLimits L hd)
    (h : Rd r (serialiseHeader hd ++ l)) :
    ∃ r', parseHeader L r = .ok (hd, r') ∧ Rd r' l := by
  simp only [serialiseHeader, List.append_assoc, List.cons_append, List.nil_append] at h
  obtain ⟨f1, f2, f3, f4⟩ := flags_decode (pal := hd.pageAssocLong) (dnr := hd.deferredNonRetain) hw.type_lt
  obtain ⟨r1, e1, k1⟩ := rd_u32 hw.number_lt h
  obtain ⟨r2, e2, k2⟩ := rd_u8 k1
  obtain ⟨r3, e3, k3⟩ := rd_readCount hw hL k2
  obtain ⟨r4, e4, k4⟩ := rd_readRefs hd.number hd.referred hw.referred_lt k3
  obtain ⟨r5, e5, k5⟩ := rd_readPage hw.page_short hw.page_lt k4
  have hlen : SegmentHeader.lengthField hd < 4294967296 := by
    unfold SegmentHeader.lengthField
    cases hdl : hd.dataLength
    · simp
    · have := hw.length_some _ hdl; simp; omega
  obtain ⟨r6, e6, k6⟩ := rd_u32 hlen k5
  refine ⟨r6, ?_, k6⟩
  have b2 : (UInt8.ofNat (SegmentHeader.flagsByte hd)).toNat = SegmentHeader.flagsByte hd := by
    simp only [UInt8.toNat_ofNat', SegmentHeader.flagsByte]; omega
  rw [b2] at e2
  unfold SegmentHeader.flagsByte at e2
  simp only [parseHeader, bind, Except.bind, e1, e2, e3, e4, e5, e6, f1, f2, f3, hw.type_ofCode]
  obtain ⟨n, t, dnr, pal, lf, ret, refs, pg, dl⟩ := hd
  cases dl with
  | none =>
    have := hw.length_none rfl
    simp only at this; subst this
    simp [SegmentHeader.lengthField, SegmentType.toCode, pure, Except.pure]
  | some m =>
    have := hw.length_some m rfl
    simp only [SegmentHeader.lengthField, Option.getD_some]
    have nm : ¬ m = 4294967295 := by omega
    simp [nm, pure, Except.pure]

/-- **Segment header round trip** over a buffer: `parseHeader L` on
`pack (serialiseHeader hd ++ l)` returns `hd` and a reader holding exactly `l`, for a
well-formed `hd` within the limits and every error stage. -/
theorem parseHeader_serialise {L : Limits} {hd : SegmentHeader}
    (hw : SegmentHeader.WF hd) (hL : SegmentHeader.WithinLimits L hd) (l : List UInt8) (st : Stage) :
    ∃ r', parseHeader L (Reader.ofByteArray (pack (serialiseHeader hd ++ l)) st) = .ok (hd, r') ∧
      Rd r' l :=
  parseHeader_rd hw hL (rd_ofByteArray _ st)

/-- The two halves of the ID string (D.4.1) as written by `be32`. -/
theorem fileId_be32 : be32 fileIdHi = [0x97, 0x4A, 0x42, 0x32] ∧ be32 fileIdLo = [0x0D, 0x0A, 0x1A, 0x0A] := by
  decide

/-- **File header round trip (T.88 D.4), reader form.** For a file header whose known page
count is a 32-bit value within `L.maxPages`, a reader holding `serialiseFileHeader fh`
followed by any bytes `l` parses back to exactly `fh`, leaving exactly `l`. -/
theorem parseFileHeader_rd {L : Limits} {fh : FileHeader} {r : Reader} {l : List UInt8}
    (hw : Encode.FileHeader.WF fh) (hL : Encode.FileHeader.WithinLimits L fh)
    (h : Rd r (serialiseFileHeader fh ++ l)) :
    ∃ r', parseFileHeader L r = .ok (fh, r') ∧ Rd r' l := by
  obtain ⟨org, ext, pc, colour⟩ := fh
  simp only [serialiseFileHeader, List.append_assoc, List.cons_append, List.nil_append] at h
  obtain ⟨r1, e1, k1⟩ := rd_u32 (by decide) h
  obtain ⟨r2, e2, k2⟩ := rd_u32 (by decide) k1
  obtain ⟨r3, e3, k3⟩ := rd_u8 k2
  have hfl : JBIG2.FileHeader.flags { organisation := org, extTemplates := ext, pageCount := pc, colour } < 16 := by
    unfold JBIG2.FileHeader.flags; split <;> split <;> split <;> split <;> omega
  simp only [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (show JBIG2.FileHeader.flags
    { organisation := org, extTemplates := ext, pageCount := pc, colour } < 256 by omega)] at e3
  cases pc with
  | none =>
    refine ⟨r3, ?_, by simpa using k3⟩
    cases org <;> cases ext <;> cases colour <;>
      simp [parseFileHeader, JBIG2.FileHeader.flags, bind, Except.bind, e1, e2, e3, readPageCount,
        pure, Except.pure, fileIdHi, fileIdLo] <;> decide
  | some n =>
    have hn := hw n rfl
    have hm := hL n rfl
    obtain ⟨r4, e4, k4⟩ := rd_u32 hn k3
    refine ⟨r4, ?_, k4⟩
    cases org <;> cases ext <;> cases colour <;>
      simp [parseFileHeader, JBIG2.FileHeader.flags, bind, Except.bind, e1, e2, e3, e4, readPageCount,
        pure, Except.pure, fileIdHi, fileIdLo, Limits.check, Limits.get, hm]


/-- Page flags whose default operator is not REPLACE decode from their encoding
(T.88 7.4.8.5), which has bit 7 clear. -/
theorem decodePageFlags_encode {fl : PageFlags} (h : fl.defaultOp ≠ .replace) (s : Stage) (o : Nat) :
    decodePageFlags s o (PageFlags.encode fl) = .ok fl ∧ PageFlags.encode fl < 128 := by
  obtain ⟨a, b, c, op, d, e⟩ := fl
  have hop : op.toNat < 4 := by cases op <;> simp_all [CombOp.toNat]
  have hof := CombOp.ofNat4_toNat op h
  refine ⟨?_, ?_⟩
  · unfold decodePageFlags PageFlags.encode
    split
    · rename_i hc
      exfalso; apply hc
      cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> simp <;> omega
    · have q : (a.toNat + 2 * b.toNat + 4 * c.toNat + 8 * op.toNat + 32 * d.toNat + 64 * e.toNat) / 8 % 4 =
          op.toNat % 4 := by
        rw [Nat.mod_eq_of_lt hop]
        cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> simp <;> omega
      have q' : CombOp.ofNat4 ((a.toNat + 2 * b.toNat + 4 * c.toNat + 8 * op.toNat + 32 * d.toNat +
          64 * e.toNat) / 8) = op := by
        unfold CombOp.ofNat4 at hof ⊢; rw [q]; exact hof
      rw [q']
      cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> simp <;> omega
  · unfold PageFlags.encode
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> simp <;> omega

/-- `expectEnd` succeeds on a reader with no bytes left. -/
theorem rd_expectEnd {r : Reader} (h : Rd r []) : expectEnd r = .ok () :=
  (expectEnd_ok_iff r).mpr (by rw [rd_atEnd h]; rfl)

/-- **Page information round trip (T.88 7.4.8).** For well-formed page information `p` within
the page limits of `L` (width; for a known height also height and area), a reader holding
exactly `serialisePageInfo p` (19 bytes, the segment's data) parses back to exactly `p` and
ends with no bytes left. The parser refuses trailing bytes, so the data must be exact. -/
theorem parsePageInfo_rd {L : Limits} {p : PageInfo} {r : Reader}
    (hw : Encode.PageInfo.WF p) (hL : Encode.PageInfo.WithinLimits L p)
    (h : Rd r (serialisePageInfo p)) :
    ∃ r', parsePageInfo L r = .ok (p, r') ∧ Rd r' [] := by
  have h' : Rd r (serialisePageInfo p ++ []) := by simpa using h
  simp only [serialisePageInfo, List.append_assoc, List.cons_append, List.nil_append] at h'
  obtain ⟨r1, e1, k1⟩ := rd_u32 hw.width_lt h'
  obtain ⟨r2, e2, k2⟩ := rd_u32 hw.height_lt k1
  obtain ⟨r3, e3, k3⟩ := rd_u32 hw.xRes_lt k2
  obtain ⟨r4, e4, k4⟩ := rd_u32 hw.yRes_lt k3
  obtain ⟨r5, e5, k5⟩ := rd_u8 k4
  obtain ⟨df, hf⟩ := decodePageFlags_encode hw.op_ne r4.stage r4.pos
  have hs : Encode.PageInfo.stripingField p < 65536 := by
    have := hw.maxStripe_lt; unfold Encode.PageInfo.stripingField; cases p.striped <;> simp <;> omega
  obtain ⟨r6, e6, k6⟩ := rd_u16 hs k5
  refine ⟨r6, ?_, k6⟩
  simp only [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (show PageFlags.encode p.flags < 256 by omega)] at e5
  have hend := rd_expectEnd k6
  have hchk : checkPageSize L p.width p.height r6.stage r.pos = .ok () := by
    unfold checkPageSize
    obtain ⟨hw1, hw2⟩ := hL
    split
    · exact (Limits.check_ok_iff _ _ _ _ _).mpr hw1
    · rename_i hu
      obtain ⟨a, b⟩ := hw2 hu
      exact (checkBitmapSize_ok_iff _ _ _ _ _).mpr ⟨hw1, a, b⟩
  have hns : ¬ (p.height = unknownPageHeight ∧ Encode.PageInfo.stripingField p < 32768) := by
    intro ⟨hu, hl⟩
    have := hw.striped_of_unknown hu
    unfold Encode.PageInfo.stripingField at hl; rw [this] at hl; simp at hl; omega
  have q1 : (32768 ≤ Encode.PageInfo.stripingField p) = (p.striped = true) := by
    have := hw.maxStripe_lt; unfold Encode.PageInfo.stripingField
    cases p.striped <;> simp <;> omega
  have q2 : Encode.PageInfo.stripingField p % 32768 = p.maxStripe := by
    have := hw.maxStripe_lt; unfold Encode.PageInfo.stripingField
    cases p.striped <;> simp <;> omega
  simp only [parsePageInfo, bind, Except.bind, e1, e2, e3, e4, e5, df, e6, hns, ↓reduceIte,
    hend, hchk, q1, q2, pure, Except.pure]
  simp

/-- **End of stripe round trip (T.88 7.4.10).** A reader holding exactly
`serialiseEndOfStripe e` (a 32-bit end row) parses back to `e` and ends with no bytes left. -/
theorem parseEndOfStripe_rd {e : EndOfStripe} {r : Reader} (hw : e.endRow < 4294967296)
    (h : Rd r (serialiseEndOfStripe e)) :
    ∃ r', parseEndOfStripe r = .ok (e, r') ∧ Rd r' [] := by
  obtain ⟨r1, e1, k1⟩ := rd_u32 (l := []) hw (by simpa [serialiseEndOfStripe] using h)
  exact ⟨r1, by simp [parseEndOfStripe, bind, Except.bind, e1, rd_expectEnd k1, pure, Except.pure], k1⟩

/-- **End of page (T.88 7.4.9).** Empty data parses, consuming nothing. -/
theorem parseEndOfPage_rd {r : Reader} (h : Rd r serialiseEndOfPage) :
    parseEndOfPage r = .ok ((), r) := by
  simp [parseEndOfPage, bind, Except.bind, rd_expectEnd h, pure, Except.pure]

/-- **End of file (T.88 7.4.11).** Empty data parses, consuming nothing. -/
theorem parseEndOfFile_rd {r : Reader} (h : Rd r serialiseEndOfFile) :
    parseEndOfFile r = .ok ((), r) := by
  simp [parseEndOfFile, bind, Except.bind, rd_expectEnd h, pure, Except.pure]

/-! ## Buffer forms -/

/-- **File header round trip** over a buffer: `parseFileHeader L` on
`pack (serialiseFileHeader fh ++ l)` returns `fh` and a reader holding exactly `l`. -/
theorem parseFileHeader_serialise {L : Limits} {fh : FileHeader}
    (hw : Encode.FileHeader.WF fh) (hL : Encode.FileHeader.WithinLimits L fh) (l : List UInt8)
    (st : Stage) :
    ∃ r', parseFileHeader L (Reader.ofByteArray (pack (serialiseFileHeader fh ++ l)) st) =
      .ok (fh, r') ∧ Rd r' l :=
  parseFileHeader_rd hw hL (rd_ofByteArray _ st)

/-- **Page information round trip** over a buffer holding exactly its 19 bytes. -/
theorem parsePageInfo_serialise {L : Limits} {p : PageInfo}
    (hw : Encode.PageInfo.WF p) (hL : Encode.PageInfo.WithinLimits L p) (st : Stage) :
    ∃ r', parsePageInfo L (Reader.ofByteArray (pack (serialisePageInfo p)) st) = .ok (p, r') ∧
      r'.atEnd = true := by
  obtain ⟨r', e, k⟩ := parsePageInfo_rd hw hL (rd_ofByteArray _ st)
  exact ⟨r', e, by rw [rd_atEnd k]; rfl⟩

/-- **End of stripe round trip** over a buffer holding exactly its 4 bytes. -/
theorem parseEndOfStripe_serialise {e : EndOfStripe} (hw : e.endRow < 4294967296) (st : Stage) :
    ∃ r', parseEndOfStripe (Reader.ofByteArray (pack (serialiseEndOfStripe e)) st) = .ok (e, r') ∧
      r'.atEnd = true := by
  obtain ⟨r', h, k⟩ := parseEndOfStripe_rd hw (rd_ofByteArray _ st)
  exact ⟨r', h, by rw [rd_atEnd k]; rfl⟩

/-! ## Corpus check: `annex-h.jbig2` (jbig2dec copy, SHA-256 `72f995d9…44fdcb`)

The first bytes of the file: the 13-byte file header, the 11-byte headers of segments 0
(offset 13), 1 (offset 48) and 2 (offset 78), the 13-byte header of segment 3 (offset 117,
two references) and the 19-byte page information data of segment 1 (offset 59). Each is
parsed and re-serialised; the bytes must come back unchanged. -/

/-- The file header of `annex-h.jbig2` (offset 0). -/
def annexHFileHeader : List UInt8 :=
  [0x97, 0x4A, 0x42, 0x32, 0x0D, 0x0A, 0x1A, 0x0A, 0x01, 0x00, 0x00, 0x00, 0x03]

/-- Segment headers of `annex-h.jbig2`: segments 0 to 3. -/
def annexHHeaders : List (List UInt8) :=
  [[0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x18],
   [0x00, 0x00, 0x00, 0x01, 0x30, 0x00, 0x01, 0x00, 0x00, 0x00, 0x13],
   [0x00, 0x00, 0x00, 0x02, 0x00, 0x01, 0x01, 0x00, 0x00, 0x00, 0x1C],
   [0x00, 0x00, 0x00, 0x03, 0x07, 0x42, 0x00, 0x02, 0x01, 0x00, 0x00, 0x00, 0x31]]

/-- The page information data of `annex-h.jbig2` (segment 1, offset 59). -/
def annexHPageInfo : List UInt8 :=
  [0x00, 0x00, 0x00, 0x40, 0x00, 0x00, 0x00, 0x38, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x01, 0x00, 0x00]

#guard match parseFileHeader {} (Reader.ofByteArray (pack annexHFileHeader) .file) with
  | .ok (fh, r) => serialiseFileHeader fh == annexHFileHeader && r.atEnd
  | .error _ => false

#guard annexHHeaders.all fun b =>
  match parseHeader {} (Reader.ofByteArray (pack b)) with
  | .ok (h, r) => serialiseHeader h == b && r.atEnd
  | .error _ => false

#guard match parsePageInfo {} (Reader.ofByteArray (pack annexHPageInfo)) with
  | .ok (p, _) => serialisePageInfo p == annexHPageInfo && p.width == 64 && p.height == 56
  | .error _ => false

#guard match parseHeader {} (Reader.ofByteArray (pack (annexHHeaders.getD 3 []))) with
  | .ok (h, _) => h.referred == [0, 2] && h.page == 1 && h.type == .immediateLosslessText
  | .error _ => false

end JBIG2.Spec.SegmentRoundTrip
