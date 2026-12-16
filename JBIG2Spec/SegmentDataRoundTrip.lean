import JBIG2Encode.SegmentData

/-!
# Round trips for the region information field and the fixed-layout data headers

Plan.md §4 (Phase 1 exit, milestone M1: "parse ∘ serialise round trip proved for segment
headers and the fixed-layout data headers" — this file is the data-header half) and §5.3;
task 1.7b. T.88 7.4.1 (region segment information field), 7.4.2.1, 7.4.3.1.1–7.4.3.1.4,
7.4.4.1, 7.4.5.1, 7.4.6.1–7.4.6.3 (with the extended template of Amd 2), 7.4.7.1–7.4.7.3 and
7.4.13 with B.2.1–B.2.3.

For every record `x` that satisfies its well-formedness predicate and every list of bytes `l`
that follows it, the parser applied to a reader holding exactly `serialise x ++ l` returns `x`
and a reader holding exactly `l` (`Rd r' l`). The theorems are stated for any reader with
`Rd r (serialise x ++ l)` (so that they compose inside a segment), and each has a corollary
over `Reader.ofByteArray (pack (serialise x ++ l))`.

The proofs follow the jpeg2000-lean pattern (progress.md, "Round-trip proofs for parsers"):
one `Rd` lemma per reader primitive (`rd_u8`, `rd_u16`, `rd_u32`, `rd_i32` of
`JBIG2/Bytes.lean`), here extended by `rd_regionInfo`, `rd_readATs` and `rd_readTextHuff`, a
chain of `obtain`s and one closing `simp` with the flag lemmas `decode*Flags_encode` of
`JBIG2/SegmentData.lean`.

At the end, `#guard`s check on the data headers of segments of T.88 Annex H.1
(`annex-h.jbig2`, bytes as in `Tests/SegmentData.lean`) that serialising the parsed header
reproduces the bytes.
-/

namespace JBIG2.Spec.SegmentDataRoundTrip

open JBIG2 JBIG2.Encode

/-! ## Reader lemmas -/

/-- A byte holding a number below 256 is read back as that number. -/
theorem rd_byte {r : Reader} {n : Nat} {l : List UInt8} (hn : n < 256)
    (h : Rd r (UInt8.ofNat n :: l)) : ∃ r', r.u8 = .ok (n, r') ∧ Rd r' l := by
  obtain ⟨r', h1, h2⟩ := rd_u8 h
  refine ⟨r', ?_, h2⟩
  rw [h1]; simp only [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hn]

/-- A well-formed region information field parses back from its 17 bytes. -/
theorem rd_regionInfo {ri : RegionInfo} {r : Reader} {l : List UInt8} (hw : RegionInfoWF ri)
    (h : Rd r (serRegionInfo ri ++ l)) :
    ∃ r', parseRegionInfo r = .ok (ri, r') ∧ Rd r' l := by
  obtain ⟨h1, h2, h3, h4⟩ := hw
  simp only [serRegionInfo, List.append_assoc, List.cons_append, List.nil_append] at h
  obtain ⟨r1, e1, k1⟩ := rd_u32 h1 h
  obtain ⟨r2, e2, k2⟩ := rd_u32 h2 k1
  obtain ⟨r3, e3, k3⟩ := rd_u32 h3 k2
  obtain ⟨r4, e4, k4⟩ := rd_u32 h4 k3
  obtain ⟨r5, e5, k5⟩ := rd_byte (by have := ri.op.toNat_lt; omega) k4
  refine ⟨r5, ?_, k5⟩
  simp [parseRegionInfo, e1, e2, e3, e4, e5, bind, Except.bind, pure, Except.pure,
    decodeRegionFlags_toNat]

/-- `n` well-formed AT pixels parse back from their `2 n` bytes. -/
theorem rd_readATs : ∀ (ps : List ATPixel) {r : Reader} {l : List UInt8}, (∀ p ∈ ps, p.WF) →
    Rd r (serATs ps ++ l) → ∃ r', readATs ps.length r = .ok (ps, r') ∧ Rd r' l
  | [], r, l, _, h => ⟨r, rfl, by simpa [serATs] using h⟩
  | p :: ps, r, l, hw, h => by
    obtain ⟨wx1, wx2, wy1, wy2⟩ := hw p (by simp)
    obtain ⟨ex, bx⟩ := toSigned8_fromSigned8 wx1 wx2
    obtain ⟨ey, byy⟩ := toSigned8_fromSigned8 wy1 wy2
    simp only [serATs, serAT, List.cons_append, List.nil_append] at h
    obtain ⟨r1, h1, hr1⟩ := rd_byte bx h
    obtain ⟨r2, h2, hr2⟩ := rd_byte byy hr1
    obtain ⟨r3, h3, hr3⟩ := rd_readATs ps (fun q hq => hw q (by simp [hq])) hr2
    refine ⟨r3, ?_, hr3⟩
    simp [readATs, readAT, bind, Except.bind, h1, h2, h3, ex, ey, pure, Except.pure]

/-- `rd_readATs` with the count given by an `ATsWF` hypothesis. -/
theorem rd_readATs' {n : Nat} {ps : List ATPixel} {r : Reader} {l : List UInt8}
    (hw : ATsWF n ps) (h : Rd r (serATs ps ++ l)) :
    ∃ r', readATs n r = .ok (ps, r') ∧ Rd r' l := by
  obtain ⟨hl, ha⟩ := hw
  subst hl
  exact rd_readATs ps ha h

/-- Huffman flags present exactly when SBHUFF = 1 parse back from their 2 bytes (or from
nothing). -/
theorem rd_readTextHuff {fl : TextFlags} {o : Option TextHuffFlags} {r : Reader}
    {l : List UInt8} (hw : TextHuffWF fl.huff o) (h : Rd r (serTextHuff o ++ l)) :
    ∃ r', readTextHuff fl r = .ok (o, r') ∧ Rd r' l := by
  cases o with
  | none =>
    simp only [TextHuffWF] at hw
    refine ⟨r, ?_, by simpa [serTextHuff] using h⟩
    simp [readTextHuff, hw]
  | some hf =>
    obtain ⟨hh, hwf⟩ := hw
    obtain ⟨e, lt⟩ := decodeTextHuffFlags_encode hwf r.stage r.pos
    have h' : Rd r (be16 hf.encode ++ l) := by simpa [serTextHuff] using h
    obtain ⟨r1, e1, k1⟩ := rd_u16 (by omega) h'
    refine ⟨r1, ?_, k1⟩
    simp [readTextHuff, hh, e1, e, bind, Except.bind, pure, Except.pure]

/-! ## Region information (7.4.1) -/

/-- **Region information round trip.** A well-formed region segment information field,
serialised in front of any bytes `l` into a buffer, parses back to itself and leaves the reader
at `l`. -/
theorem parseRegionInfo_ser (ri : RegionInfo) (l : List UInt8) (st : Stage)
    (hw : RegionInfoWF ri) :
    ∃ r', parseRegionInfo (Reader.ofByteArray (pack (serRegionInfo ri ++ l)) st) = .ok (ri, r') ∧
      Rd r' l :=
  rd_regionInfo hw (rd_ofByteArray _ st)

/-! ## Symbol dictionary (7.4.2.1) -/

/-- **Symbol dictionary header round trip** (any reader). A well-formed symbol dictionary
data header parses back from its serialisation followed by `l`, leaving the reader at `l`. -/
theorem rd_symbolDictHeader {hd : SymbolDictHeader} {r : Reader} {l : List UInt8}
    (hw : SymbolDictHeaderWF hd) (h : Rd r (serSymbolDictHeader hd ++ l)) :
    ∃ r', parseSymbolDictHeader r = .ok (hd, r') ∧ Rd r' l := by
  obtain ⟨fl, ats, rats, ex, nw⟩ := hd
  obtain ⟨hf, ha, hra, hex, hnw⟩ := hw
  dsimp only at *
  obtain ⟨e0, lt⟩ := decodeSymbolDictFlags_encode hf r.stage r.pos
  simp only [serSymbolDictHeader, List.append_assoc] at h
  obtain ⟨r1, e1, k1⟩ := rd_u16 lt h
  obtain ⟨r2, e2, k2⟩ := rd_readATs' ha k1
  obtain ⟨r3, e3, k3⟩ := rd_readATs' hra k2
  obtain ⟨r4, e4, k4⟩ := rd_u32 hex k3
  obtain ⟨r5, e5, k5⟩ := rd_u32 hnw k4
  refine ⟨r5, ?_, k5⟩
  simp [parseSymbolDictHeader, bind, Except.bind, pure, Except.pure, e0, e1, e2, e3, e4, e5]

/-- **Symbol dictionary header round trip.** A well-formed symbol dictionary data header,
serialised in front of any bytes `l` into a buffer, parses back to itself and leaves the
reader at `l`. -/
theorem parseSymbolDictHeader_ser (hd : SymbolDictHeader) (l : List UInt8) (st : Stage)
    (hw : SymbolDictHeaderWF hd) :
    ∃ r', parseSymbolDictHeader (Reader.ofByteArray (pack (serSymbolDictHeader hd ++ l)) st) =
      .ok (hd, r') ∧ Rd r' l :=
  rd_symbolDictHeader hw (rd_ofByteArray _ st)

/-! ## Text region, fixed part (7.4.3.1.1–7.4.3.1.4) -/

/-- **Text region header round trip** (any reader). The fixed part of a well-formed text
region data header parses back from its serialisation followed by `l` (in practice the symbol
ID Huffman table or the coded data), leaving the reader at `l`. -/
theorem rd_textRegionHeader {hd : TextRegionHeader} {r : Reader} {l : List UInt8}
    (hw : TextRegionHeaderWF hd) (h : Rd r (serTextRegionHeader hd ++ l)) :
    ∃ r', parseTextRegionHeader r = .ok (hd, r') ∧ Rd r' l := by
  obtain ⟨ri, fl, hfl, rats, n⟩ := hd
  obtain ⟨hri, hf, hh, hra, hn⟩ := hw
  dsimp only at *
  obtain ⟨e0, lt⟩ := decodeTextFlags_encode hf
  simp only [serTextRegionHeader, List.append_assoc] at h
  obtain ⟨r1, e1, k1⟩ := rd_regionInfo hri h
  obtain ⟨r2, e2, k2⟩ := rd_u16 lt k1
  obtain ⟨r3, e3, k3⟩ := rd_readTextHuff hh k2
  obtain ⟨r4, e4, k4⟩ := rd_readATs' hra k3
  obtain ⟨r5, e5, k5⟩ := rd_u32 hn k4
  refine ⟨r5, ?_, k5⟩
  simp [parseTextRegionHeader, bind, Except.bind, pure, Except.pure, e0, e1, e2, e3, e4, e5]

/-- **Text region header round trip.** The fixed part of a well-formed text region data
header, serialised in front of any bytes `l` into a buffer, parses back to itself and leaves
the reader at `l`. -/
theorem parseTextRegionHeader_ser (hd : TextRegionHeader) (l : List UInt8) (st : Stage)
    (hw : TextRegionHeaderWF hd) :
    ∃ r', parseTextRegionHeader (Reader.ofByteArray (pack (serTextRegionHeader hd ++ l)) st) =
      .ok (hd, r') ∧ Rd r' l :=
  rd_textRegionHeader hw (rd_ofByteArray _ st)

/-! ## Pattern dictionary (7.4.4.1) -/

/-- **Pattern dictionary header round trip** (any reader). A well-formed pattern dictionary
data header parses back from its 7 bytes followed by `l`, leaving the reader at `l`. -/
theorem rd_patternDictHeader {hd : PatternDictHeader} {r : Reader} {l : List UInt8}
    (hw : hd.WF) (h : Rd r (serPatternDictHeader hd ++ l)) :
    ∃ r', parsePatternDictHeader r = .ok (hd, r') ∧ Rd r' l := by
  obtain ⟨mmr, t, w, ht, g⟩ := hd
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hw
  dsimp only at *
  obtain ⟨e0, lt⟩ := decodePatternFlags_encode mmr t h1 r.stage r.pos
  simp only [serPatternDictHeader, PatternDictHeader.encodeFlags, List.cons_append,
    List.nil_append] at h
  obtain ⟨r1, e1, k1⟩ := rd_byte (by omega) h
  obtain ⟨r2, e2, k2⟩ := rd_byte h3 k1
  obtain ⟨r3, e3, k3⟩ := rd_byte h5 k2
  obtain ⟨r4, e4, k4⟩ := rd_u32 h6 k3
  refine ⟨r4, ?_, k4⟩
  simp [parsePatternDictHeader, checkPatternSide, bind, Except.bind, pure, Except.pure, e0, e1,
    e2, e3, e4, Nat.pos_iff_ne_zero.mp h2, Nat.pos_iff_ne_zero.mp h4]

/-- **Pattern dictionary header round trip.** A well-formed pattern dictionary data header,
serialised in front of any bytes `l` into a buffer, parses back to itself and leaves the
reader at `l`. -/
theorem parsePatternDictHeader_ser (hd : PatternDictHeader) (l : List UInt8) (st : Stage)
    (hw : hd.WF) :
    ∃ r', parsePatternDictHeader (Reader.ofByteArray (pack (serPatternDictHeader hd ++ l)) st) =
      .ok (hd, r') ∧ Rd r' l :=
  rd_patternDictHeader hw (rd_ofByteArray _ st)

/-! ## Halftone region (7.4.5.1) -/

/-- **Halftone region header round trip** (any reader). A well-formed halftone region data
header parses back from its 38 bytes followed by `l`, leaving the reader at `l`. -/
theorem rd_halftoneHeader {hd : HalftoneHeader} {r : Reader} {l : List UInt8}
    (hw : HalftoneHeaderWF hd) (h : Rd r (serHalftoneHeader hd ++ l)) :
    ∃ r', parseHalftoneHeader r = .ok (hd, r') ∧ Rd r' l := by
  obtain ⟨ri, fl, gw, gh, gx, gy, vx, vy⟩ := hd
  obtain ⟨hri, hf, hgw, hgh, hx1, hx2, hy1, hy2, hvx, hvy⟩ := hw
  dsimp only at *
  have dfl : ∀ s o, decodeHalftoneFlags s o fl.encode = .ok fl :=
    fun s o => (decodeHalftoneFlags_encode hf s o).1
  have lt := (decodeHalftoneFlags_encode hf .segment 0).2
  simp only [serHalftoneHeader, List.append_assoc, List.cons_append, List.nil_append] at h
  obtain ⟨r1, e1, k1⟩ := rd_regionInfo hri h
  obtain ⟨r2, e2, k2⟩ := rd_byte lt k1
  obtain ⟨r3, e3, k3⟩ := rd_u32 hgw k2
  obtain ⟨r4, e4, k4⟩ := rd_u32 hgh k3
  obtain ⟨r5, e5, k5⟩ := rd_i32 hx1 hx2 k4
  obtain ⟨r6, e6, k6⟩ := rd_i32 hy1 hy2 k5
  obtain ⟨r7, e7, k7⟩ := rd_u16 hvx k6
  obtain ⟨r8, e8, k8⟩ := rd_u16 hvy k7
  refine ⟨r8, ?_, k8⟩
  simp [parseHalftoneHeader, bind, Except.bind, pure, Except.pure, dfl, e1, e2, e3, e4, e5, e6,
    e7, e8]

/-- **Halftone region header round trip.** A well-formed halftone region data header,
serialised in front of any bytes `l` into a buffer, parses back to itself and leaves the
reader at `l`. -/
theorem parseHalftoneHeader_ser (hd : HalftoneHeader) (l : List UInt8) (st : Stage)
    (hw : HalftoneHeaderWF hd) :
    ∃ r', parseHalftoneHeader (Reader.ofByteArray (pack (serHalftoneHeader hd ++ l)) st) =
      .ok (hd, r') ∧ Rd r' l :=
  rd_halftoneHeader hw (rd_ofByteArray _ st)

/-! ## Generic region (7.4.6.1–7.4.6.3) -/

/-- **Generic region header round trip** (any reader). A well-formed generic region data
header — MMR, any GBTEMPLATE, or the extended template with its 12 AT pixels — parses back from
its serialisation followed by `l`, leaving the reader at `l`. -/
theorem rd_genericRegionHeader {hd : GenericRegionHeader} {r : Reader} {l : List UInt8}
    (hw : GenericRegionHeaderWF hd) (h : Rd r (serGenericRegionHeader hd ++ l)) :
    ∃ r', parseGenericRegionHeader r = .ok (hd, r') ∧ Rd r' l := by
  obtain ⟨ri, fl, ats⟩ := hd
  obtain ⟨hri, hf, ha⟩ := hw
  dsimp only at *
  have dfl : ∀ s o, decodeGenericFlags s o fl.encode = .ok fl :=
    fun s o => (decodeGenericFlags_encode hf s o).1
  have lt := (decodeGenericFlags_encode hf .segment 0).2
  simp only [serGenericRegionHeader, List.append_assoc, List.cons_append, List.nil_append] at h
  obtain ⟨r1, e1, k1⟩ := rd_regionInfo hri h
  obtain ⟨r2, e2, k2⟩ := rd_byte (by omega) k1
  obtain ⟨r3, e3, k3⟩ := rd_readATs' ha k2
  refine ⟨r3, ?_, k3⟩
  simp [parseGenericRegionHeader, bind, Except.bind, pure, Except.pure, dfl, e1, e2, e3]

/-- **Generic region header round trip.** A well-formed generic region data header (extended
template included), serialised in front of any bytes `l` into a buffer, parses back to itself
and leaves the reader at `l`. -/
theorem parseGenericRegionHeader_ser (hd : GenericRegionHeader) (l : List UInt8) (st : Stage)
    (hw : GenericRegionHeaderWF hd) :
    ∃ r', parseGenericRegionHeader
        (Reader.ofByteArray (pack (serGenericRegionHeader hd ++ l)) st) = .ok (hd, r') ∧
      Rd r' l :=
  rd_genericRegionHeader hw (rd_ofByteArray _ st)

/-! ## Generic refinement region (7.4.7.1–7.4.7.3) -/

/-- **Refinement region header round trip** (any reader). A well-formed generic refinement
region data header parses back from its serialisation followed by `l`, leaving the reader at
`l`. -/
theorem rd_refineRegionHeader {hd : RefineRegionHeader} {r : Reader} {l : List UInt8}
    (hw : RefineRegionHeaderWF hd) (h : Rd r (serRefineRegionHeader hd ++ l)) :
    ∃ r', parseRefineRegionHeader r = .ok (hd, r') ∧ Rd r' l := by
  obtain ⟨ri, fl, ats⟩ := hd
  obtain ⟨hri, hf, ha⟩ := hw
  dsimp only at *
  have dfl : ∀ s o, decodeRefineFlags s o fl.encode = .ok fl :=
    fun s o => (decodeRefineFlags_encode hf s o).1
  have lt := (decodeRefineFlags_encode hf .segment 0).2
  simp only [serRefineRegionHeader, List.append_assoc, List.cons_append, List.nil_append] at h
  obtain ⟨r1, e1, k1⟩ := rd_regionInfo hri h
  obtain ⟨r2, e2, k2⟩ := rd_byte (by omega) k1
  obtain ⟨r3, e3, k3⟩ := rd_readATs' ha k2
  refine ⟨r3, ?_, k3⟩
  simp [parseRefineRegionHeader, bind, Except.bind, pure, Except.pure, dfl, e1, e2, e3]

/-- **Refinement region header round trip.** A well-formed generic refinement region data
header, serialised in front of any bytes `l` into a buffer, parses back to itself and leaves
the reader at `l`. -/
theorem parseRefineRegionHeader_ser (hd : RefineRegionHeader) (l : List UInt8) (st : Stage)
    (hw : RefineRegionHeaderWF hd) :
    ∃ r', parseRefineRegionHeader
        (Reader.ofByteArray (pack (serRefineRegionHeader hd ++ l)) st) = .ok (hd, r') ∧
      Rd r' l :=
  rd_refineRegionHeader hw (rd_ofByteArray _ st)

/-! ## Code table (7.4.13, B.2.1–B.2.3) -/

/-- **Code table header round trip** (any reader). A well-formed code table header parses
back from its 9 bytes followed by `l` (the table lines), leaving the reader at `l`. -/
theorem rd_codeTableHeader {hd : CodeTableHeader} {r : Reader} {l : List UInt8}
    (hw : hd.WF) (h : Rd r (serCodeTableHeader hd ++ l)) :
    ∃ r', parseCodeTableHeader r = .ok (hd, r') ∧ Rd r' l := by
  obtain ⟨oob, ps, rs, lo, hi⟩ := hd
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hw
  dsimp only at *
  obtain ⟨e0, lt⟩ := decodeCodeTableFlags_encode oob ps rs h1 h2 h3 h4 r.stage r.pos
  simp only [serCodeTableHeader, CodeTableHeader.encodeFlags, List.append_assoc,
    List.cons_append, List.nil_append] at h
  obtain ⟨r1, e1, k1⟩ := rd_byte (by omega) h
  obtain ⟨r2, e2, k2⟩ := rd_i32 h5 h6 k1
  obtain ⟨r3, e3, k3⟩ := rd_i32 h7 h8 k2
  refine ⟨r3, ?_, k3⟩
  simp [parseCodeTableHeader, bind, Except.bind, pure, Except.pure, e0, e1, e2, e3]

/-- **Code table header round trip.** A well-formed code table header, serialised in front of
any bytes `l` into a buffer, parses back to itself and leaves the reader at `l`. -/
theorem parseCodeTableHeader_ser (hd : CodeTableHeader) (l : List UInt8) (st : Stage)
    (hw : hd.WF) :
    ∃ r', parseCodeTableHeader (Reader.ofByteArray (pack (serCodeTableHeader hd ++ l)) st) =
      .ok (hd, r') ∧ Rd r' l :=
  rd_codeTableHeader hw (rd_ofByteArray _ st)

/-! ## Checks on T.88 Annex H.1 (`annex-h.jbig2`) -/

/-- `true` when `parse` reads a header from exactly the bytes `b` and serialising that header
gives back `b`. -/
def reserialises {α : Type} (parse : Reader → Except Error (α × Reader)) (ser : α → List UInt8)
    (b : List UInt8) : Bool :=
  match parse (Reader.ofByteArray (pack b) .segment) with
  | .ok (x, r) => r.atEnd && ser x == b
  | .error _ => false

-- segment 0: Huffman symbol dictionary; segment 9: SDTEMPLATE 2 with one AT pixel
#guard reserialises parseSymbolDictHeader serSymbolDictHeader [0x00, 0x01, 0, 0, 0, 1, 0, 0, 0, 1]
#guard reserialises parseSymbolDictHeader serSymbolDictHeader
  [0x08, 0x00, 0x02, 0xFF, 0, 0, 0, 2, 0, 0, 0, 2]
-- segment 17: refinement/aggregation with two refinement AT pixels
#guard reserialises parseSymbolDictHeader serSymbolDictHeader
  [0x08, 0x02, 0x02, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0, 0, 0, 3, 0, 0, 0, 2]
-- segment 3: Huffman text region (with Huffman flags); segment 10: arithmetic text region
#guard reserialises parseTextRegionHeader serTextRegionHeader
  [0, 0, 0, 0x25, 0, 0, 0, 0x08, 0, 0, 0, 0x04, 0, 0, 0, 0x01, 0, 0x0C, 0x09, 0x00, 0x10,
    0, 0, 0, 5]
#guard reserialises parseTextRegionHeader serTextRegionHeader
  [0, 0, 0, 0x25, 0, 0, 0, 0x08, 0, 0, 0, 0x04, 0, 0, 0, 0x01, 0, 0x0C, 0x08, 0, 0, 0, 5]
-- segment 18: text region with refinement (SBRTEMPLATE 1)
#guard reserialises parseTextRegionHeader serTextRegionHeader
  [0, 0, 0, 0x25, 0, 0, 0, 0x08, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x8C, 0x12, 0, 0, 0, 4]
-- segment 4: MMR generic region; segment 11: template 0, TPGDON, four AT pixels
#guard reserialises parseGenericRegionHeader serGenericRegionHeader
  [0, 0, 0, 0x36, 0, 0, 0, 0x2C, 0, 0, 0, 0x04, 0, 0, 0, 0x0B, 0, 0x01]
#guard reserialises parseGenericRegionHeader serGenericRegionHeader
  [0, 0, 0, 0x36, 0, 0, 0, 0x2C, 0, 0, 0, 0x04, 0, 0, 0, 0x0B, 0, 0x08, 0x03, 0xFF, 0xFD, 0xFF,
    0x02, 0xFE, 0xFE, 0xFE]
-- segments 5 and 12: pattern dictionaries (MMR; HDTEMPLATE 3)
#guard reserialises parsePatternDictHeader serPatternDictHeader [0x01, 0x04, 0x04, 0, 0, 0, 0x0F]
#guard reserialises parsePatternDictHeader serPatternDictHeader [0x06, 0x04, 0x04, 0, 0, 0, 0x0F]
-- segments 6 and 13: halftone regions (HMMR; HTEMPLATE 1)
#guard reserialises parseHalftoneHeader serHalftoneHeader
  [0, 0, 0, 0x20, 0, 0, 0, 0x24, 0, 0, 0, 0x10, 0, 0, 0, 0x0F, 0, 0x01,
    0, 0, 0, 8, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0x04, 0, 0, 0]
#guard reserialises parseHalftoneHeader serHalftoneHeader
  [0, 0, 0, 0x20, 0, 0, 0, 0x24, 0, 0, 0, 0x10, 0, 0, 0, 0x0F, 0, 0x02,
    0, 0, 0, 8, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0x04, 0, 0, 0]
-- Annex H.1 has no refinement region and no code table: the hand-built headers of
-- `Tests/SegmentData.lean` (template 0 with AT (-1, -1) twice; HTLOW -5, HTHIGH 100), and an
-- extended-template generic region (12 AT pixels).
#guard reserialises parseRefineRegionHeader serRefineRegionHeader
  [0, 0, 1, 0, 0, 0, 0, 0x20, 0, 0, 0, 5, 0, 0, 0, 7, 0, 0x02, 0xFF, 0xFF, 0xFF, 0xFF]
#guard reserialises parseCodeTableHeader serCodeTableHeader
  [0x57, 0xFF, 0xFF, 0xFF, 0xFB, 0, 0, 0, 100]
#guard reserialises parseGenericRegionHeader serGenericRegionHeader
  ([0, 0, 1, 0, 0, 0, 0, 0x20, 0, 0, 0, 5, 0, 0, 0, 7, 0, 0x10] ++
    (List.range 12).flatMap fun i => [UInt8.ofNat i, 0xFF])
-- a different serialisation is not accepted: a text region with a nonzero reserved region bit
#guard reserialises parseTextRegionHeader serTextRegionHeader
  [0, 0, 0, 0x25, 0, 0, 0, 0x08, 0, 0, 0, 0x04, 0, 0, 0, 0x01, 0x10, 0x0C, 0x08, 0, 0, 0, 5] == false

end JBIG2.Spec.SegmentDataRoundTrip
