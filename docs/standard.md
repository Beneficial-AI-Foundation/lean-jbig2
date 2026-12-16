# The standard: which text, which clause, which module

This page records which text of ITU-T T.88 the specification (`JBIG2Spec/`) follows, where
each clause and annex lands in the code, what the 2018 edition added and how the project
treats it, what Annex H contains, and what the PDF standard says about embedded JBIG2
streams. The text of the standard is never committed to this repository; this page
paraphrases it and cites clause numbers, field names and flag names only.

## 1. Edition followed and provenance

**Status (2026-12-16): no text of T.88 has been read yet in this project.** The ITU host
could not be reached from the sandbox, so every clause number below comes from secondary
sources: other decoders' code comments and our own byte-level walk of the Annex H.1
stream. These are listed in §1.2. The sources are consistent with one another, but none of
them is the standard.

**Edition targeted: T.88 (08/2018), identical to ISO/IEC 14492:2019.** Clause numbers in the
ledger, in module docs and on this page are those of the 2018 edition, as cited by the
SerenityOS decoder, which was written against the 2018 PDF (see below). If the 2018 text
cannot be obtained, Plan §10 falls back to 02/2000 + Amendment 2. Before relying on that
fallback, check whether its clause numbering differs from the 2018 numbering used here.
Amendment 3 inserted clause 6.8 and possibly later subclauses of 7.4.

### 1.1 What was tried (2026-12-16)

| URL | Result |
|---|---|
| `https://www.itu.int/rec/T-REC-T.88` | HTTP 403 from the sandbox proxy: "Approval required for www.itu.int:443" |
| `https://www.itu.int/rec/T-REC-T.88-201808-I/en` | same 403 |
| `https://www.itu.int/rec/T-REC-T.88-200002-I/en` | same 403 |
| `https://pdfa.org/resource/iso-32000-2/` | HTTP 403, "Approval required for pdfa.org:443" |
| `https://opensource.adobe.com/dc-acrobat-sdk-docs/pdfstandards/PDF32000_2008.pdf` | HTTP 403, "Approval required for opensource.adobe.com:443" |
| `https://developer.adobe.com/…/PDF_ISO_32000-2.pdf` | HTTP 403, "Approval required for developer.adobe.com:443" |

No attempt was made to get around these blocks. The ITU's amendment PDFs and the 2018
`!!PDF-E` link were not tried, because the whole host is blocked. No PDF of T.88 or of
ISO 32000 is held, so no SHA-256 is recorded.

**A lead for the human.** SerenityOS `JBIG2Loader.cpp` (commit below, lines 20–21) says that
the 2018 specification PDF, `ITU-T_T_88__08_2018.pdf`, is inside the ZIP file on the
`T-REC-T.88-201808-I` page. That is the free "software" ZIP (`T-REC-T.88-201808-I!!SOFT-ZST-E`,
about 7.9 MB) noted by the wave-0 survey. If true, the 2018 text is a free download and the
Plan §10 question resolves to "08/2018". This needs one fetch from an unblocked host. Keep
the ZIP out of the repository, and record its SHA-256 and size here.

### 1.2 Secondary sources actually read (all via GitHub, 2026-12-16)

| Tag | Source | Pinned commit | What it gave |
|---|---|---|---|
| [S] | SerenityOS `Userland/Libraries/LibGfx/ImageFormats/JBIG2Loader.cpp`, `JBIG2Shared.h` (BSD-2-Clause) | `5ed6498235ddb6ef5aef8a80a5f0d3863b70e0e5` | 2018 clause, table and figure numbers quoted in comments; segment type numbers; flag bit positions; the reference rules of 7.3.1 and 7.3.2, quoted |
| [J] | jbig2dec `jbig2.c`, `jbig2_segment.c`, `jbig2_page.c` (AGPL; read only, nothing copied) | `27817ffbb6aa4ba9d3ef4601538c1f83a74de5b9` | 2000-edition clause numbers in comments; how a widely deployed decoder treats the Amd 2 and Amd 3 bits |
| [H] | hayro-jbig2 `src/file.rs`, `segment.rs`, `page_info.rs`, `decode/generic.rs`, `CHANGELOG.md` (Apache-2.0 OR MIT) | `82b252bc7431a7ba9e196620ae2a278d33e8905d` | extended-template header layout (12 AT pixels) and nominal positions; file and page flag bits |
| [W] | our own segment walk of jbig2dec's `annex-h.jbig2` (860 bytes, SHA-256 `72f995d9ca340913d0558ce49ea61226c6c6e423b28a63111d537455e944fdcb`) | jbig2dec commit above | the contents of Annex H.1 (§4) |
| [L] | the ledger's wave-0 survey (Gotchas, "From the wave-0 survey of sources") | — | ITU page contents, Amd 2 field names, ISO 32000-1 §7.4.7 (read in full by that survey) |

Every row of the tables below has a tag. **Re-check every row against the standard's text
once it is available, and record that it was checked in this column or in a note.**

## 2. Clause / annex → Plan §3 stage → module

Stages are those of the Plan §3 diagram. Modules are the paths of Plan §12 and of the
ledger's task rows (task ID in brackets). Modules marked † are named by a ledger row but
not by Plan §12. In each row the `JBIG2Spec/` module is the specification, the `JBIG2/`
module is the fast decoder, and the `JBIG2Encode/` module is the reference encoder.

### Clause 6 — decoding procedures

| Clause (2018) | Content | Stage | Modules (task) | Src |
|---|---|---|---|---|
| 6.2 (6.2.2 parameters; 6.2.5 arithmetic; 6.2.5.2 coding order and edges; 6.2.5.3 fixed and adaptive templates, Figures 3–6; Figure 7 the AT window; 6.2.5.7 decoding the bitmap incl. typical prediction TPGDON; skip mask) | generic region decoding procedure | Generic | `JBIG2Spec/Generic.lean` (3.3), `JBIG2/Generic.lean` (3.4), `JBIG2Encode/Generic.lean` (3.5), `JBIG2Spec/GenericEquiv.lean` (3.6), `JBIG2Spec/GenericRoundTrip.lean` (3.5) | [S] |
| 6.2.6 | MMR (T.6) coding inside JBIG2 | Mmr | `JBIG2Spec/Mmr.lean`, `JBIG2Encode/Mmr.lean` (3.7), `JBIG2/Mmr.lean`, `JBIG2Spec/MmrEquiv.lean` (3.8) | [S] |
| 6.3 (6.3.2; 6.3.5.3 templates; 6.3.5.6 decoding incl. TPGRON) | generic refinement region decoding procedure | Refine | `JBIG2Spec/Refine.lean` (4.1), `JBIG2/Refine.lean` (4.2), `JBIG2Encode/Refine.lean`, `JBIG2Spec/RefineRoundTrip.lean` (4.3), `JBIG2Spec/RefineEquiv.lean` (4.4) | [S] |
| 6.4 (6.4.2; 6.4.5 procedure; 6.4.6 strip delta T; 6.4.7 first S; 6.4.8 subsequent S; 6.4.9 T; 6.4.10 symbol ID; 6.4.11 instance bitmap, 6.4.11.1–4 refinement deltas) | text region decoding procedure | Text | `JBIG2Spec/Text.lean` (5.1), `JBIG2/Text.lean` (5.3), `JBIG2Encode/Text.lean` (5.5), `JBIG2Spec/TextEquiv.lean` (5.7) | [S] |
| 6.4.12 | colour section of a text region (Amd 3) | — | rejected `unsupported` (§3) | [S] |
| 6.5 (6.5.2; 6.5.5 procedure; 6.5.6 delta height; 6.5.7 delta width; 6.5.8 symbol bitmap: 6.5.8.1 direct, 6.5.8.2 refinement/aggregate with 6.5.8.2.1–4; 6.5.9 height-class collective bitmap; 6.5.10 export) | symbol dictionary decoding procedure | SymbolDict | `JBIG2Spec/SymbolDict.lean` (5.2), `JBIG2/SymbolDict.lean` (5.4), `JBIG2Encode/SymbolDict.lean` (5.5), `JBIG2Spec/SymbolDictEquiv.lean` (5.8) | [S] |
| 6.6 (6.6.2; 6.6.5; 6.6.5.1 skip bitmap HSKIP; 6.6.5.2 rendering the patterns) | halftone region decoding procedure | Halftone | `JBIG2Spec/Halftone.lean` (6.1), `JBIG2/Halftone.lean` (6.2), `JBIG2Encode/Halftone.lean` (6.3), `JBIG2Spec/HalftoneEquiv.lean` (6.4) | [S] |
| 6.7 (6.7.2) | pattern dictionary decoding procedure | PatternDict | `JBIG2Spec/PatternDict.lean` (6.1), `JBIG2/PatternDict.lean` (6.2) | [S] |
| 6.8 | colour palette decoding (Amd 3) | — | rejected `unsupported` (§3) | [L] |

### Clause 7 — control decoding procedure and segment syntax

| Clause (2018) | Content | Stage | Modules (task) | Src |
|---|---|---|---|---|
| 7.1 | general description: the control procedure | Page / Decode | `JBIG2/Decode.lean` (3.10, completed in 7.2), `JBIG2Spec/Decode.lean` (8.1) | [S] |
| 7.2 (7.2.2 number; 7.2.3 flags; 7.2.4 referred-to count and retention; 7.2.5 referred-to numbers; 7.2.6 page association; 7.2.7 data length, incl. the unknown-length value) | segment header syntax | Segment | `JBIG2/Segment.lean` (1.2), `JBIG2Encode/Segment.lean`, `JBIG2Spec/SegmentRoundTrip.lean` (1.7) | [S][J] |
| 7.3 (7.3.1 rules for segment references; 7.3.2 rules for page associations) | segment types and their reference rules | Segment, Structure | type enumeration in `JBIG2/Segment.lean` (1.2); rules in `JBIG2/Structure.lean` (1.6) | [S] |
| 7.4.1 | region segment information field (17 bytes) | Segment | `JBIG2/Region.lean` (1.4) | [S] |
| 7.4.2 (7.4.2.1.1–6 header; 7.4.2.2 decoding) | symbol dictionary segment | SymbolDict | `JBIG2/SegmentData.lean` (1.5), `JBIG2/SymbolSegment.lean`† (5.6) | [S] |
| 7.4.3 (7.4.3.1.1–5 header; 7.4.3.1.7 symbol ID Huffman table; 7.4.3.2 decoding) | text region segment | Text | `JBIG2/SegmentData.lean` (1.5), `JBIG2/TextSegment.lean`† (5.6) | [S] |
| 7.4.4 (7.4.4.1.1–4; 7.4.4.2) | pattern dictionary segment | PatternDict | `JBIG2/SegmentData.lean` (1.5), `JBIG2/HalftoneSegment.lean`† (6.5) | [S] |
| 7.4.5 (7.4.5.1.1–3; 7.4.5.2) | halftone region segment | Halftone | `JBIG2/SegmentData.lean` (1.5), `JBIG2/HalftoneSegment.lean`† (6.5) | [S] |
| 7.4.6 (7.4.6.1 header; 7.4.6.2 flags; 7.4.6.3 AT flags; 7.4.6.4 decoding) | generic region segment | Generic | `JBIG2/SegmentData.lean` (1.5), `JBIG2/GenericSegment.lean`† (3.9) | [S] |
| 7.4.7 (7.4.7.2 flags; 7.4.7.3 AT flags; 7.4.7.4 reference bitmap selection; 7.4.7.5 decoding) | generic refinement region segment | Refine | `JBIG2/SegmentData.lean` (1.5), `JBIG2/RefineSegment.lean`† (4.7) | [S] |
| 7.4.8 (7.4.8.5 page segment flags; 7.4.8.6 striping) | page information segment (19 bytes) | Page | `JBIG2/PageInfo.lean` (1.4), `JBIG2/Page.lean` (3.9) | [S][J] |
| 7.4.9 | end of page (empty) | Page | `JBIG2/Region.lean` or `JBIG2/PageInfo.lean` (1.4) | [S] |
| 7.4.10 | end of stripe (one 4-byte Y coordinate) | Page | `JBIG2/PageInfo.lean` (1.4), `JBIG2/Page.lean` (3.9, 7.2) | [S] |
| 7.4.11 | end of file (empty) | File | (1.4) | [S] |
| 7.4.12 | profiles | Segment | parsed and kept (1.4) | [L][J] |
| 7.4.13 | code table segment (data per B.2) | Huffman | `JBIG2/Huffman.lean` (4.6), wiring (4.7) | [S] |
| 7.4.14 | extension segment | Segment | skipped unless marked necessary, then `unsupported` (1.4) | [S][J] |
| 7.4.15 (7.4.15.1 single-byte, 7.4.15.2 multi-byte coded comment) | the comment extensions | Segment | skipped (1.4) | [S] |
| colour palette segment syntax (type 54; its subclause is not identified in any source read) | Amd 3 | — | rejected `unsupported` (1.5) | [S][J] |

The ledger's row 1.4 places the extension segment at 7.4.14. [S] agrees, and puts the two
comment types (which are extension types) at 7.4.15.

### Clause 8 and annexes

| Clause / annex | Content | Stage | Modules (task) | Src |
|---|---|---|---|---|
| 8.1 | decoder model (page buffer from page information, steps 1–3) | Page | `JBIG2/Page.lean` (3.9) | [S] |
| 8.2 | page image composition: the five operators, default pixel, override rule, intermediate vs immediate regions (step 5 a–e) | Page | `JBIG2/Bitmap.lean`, `JBIG2Spec/Bitmap.lean` (3.1); `JBIG2/Combine.lean`†, `JBIG2Spec/CombineEquiv.lean`† (3.2); `JBIG2/Page.lean` (3.9) | [S] |
| Annex A | arithmetic integer decoding (`IAx`: IADH, IADW, IAEX, IAAI, IADT, IAFS, IADS, IAIT, IARI, IARDW, IARDH, IARDX, IARDY) and `IAID` | IntDecode | `JBIG2Spec/IntCode.lean`, `JBIG2Encode/IntCode.lean` (2.6), `JBIG2/IntDecode.lean` (2.7), `JBIG2Spec/IntCodeRoundTrip.lean`, `JBIG2Spec/IntCodeEquiv.lean` (2.8) | [S] (the list of procedure names comes from the decoding procedures that call them; re-check) |
| Annex B (B.1 table model; B.2 code table segment data, B.2.1–B.2.3; B.3 code assignment; B.4 decoding; B.5 the standard tables B.1–B.15) | Huffman tables | Huffman | `JBIG2Spec/Huffman.lean`, `JBIG2Spec/HuffmanTables.lean` (4.5), `JBIG2/Huffman.lean`, `JBIG2Encode/Huffman.lean`, `JBIG2Spec/HuffmanEquiv.lean` (4.6) | [S] for B.1–B.3; B.4, B.5 from the ledger [L] |
| Annex C | grey-scale image decoding (Gray-coded bit planes) | Halftone | `JBIG2Spec/GrayScale.lean`† (6.1), `JBIG2/Halftone.lean` (6.2) | [S] |
| Annex D (D.1 sequential; D.2 random access; D.3 embedded; D.4.1 ID string; D.4.2 flags; D.4.3 page count) | file formats | File | `JBIG2/File.lean` (1.3) | [S][J] |
| Annex E (incl. E.3.7 reset statistics, E.3.8 retain statistics between symbol dictionaries) | arithmetic coding (MQ) | MQ | `JBIG2Spec/MQ.lean` (2.1), `JBIG2Encode/MQ.lean` (2.2), `JBIG2/MQ.lean` (2.3), `JBIG2Spec/MQRoundTrip.lean` (2.4), `JBIG2Spec/MQEquiv.lean`, `JBIG2Spec/MQTable.lean` (2.5) | [S]; Plan §2 also names Annex G for the coder — not identified in any source read |
| Annex H (H.1, H.2) | datastream example; arithmetic test sequence | tests | §4 | [W][L] |
| Annex K | electronic conformance data and sample software | corpus | `corpus/manifest.json` (0.6) | [L] |
| Annexes F, G, I, J | not mapped: their titles were not found in any source read (Annex F probably holds the profiles that 7.4.12 refers to) | — | — | — |

## 3. What the 2018 edition added to the 02/2000 text

The 2018 edition merges three amendments. Amendment 1 (2003; erratum 2004) covers
encoding and does not concern a decoder [S]. Amendment 2 (2003) adds the extended
template. Amendment 3 (2011) adds colour [S]. Clause numbers are the 2018 ones.

| Feature | Where (2018) | Bit / field | Project treatment | Src |
|---|---|---|---|---|
| File header: "uses templates with 12 AT pixels" | D.4.2 | file header flags bit 2 (`0x04`) | **In scope.** Parsed and kept (1.3). It is a declaration; the generic region flag below governs decoding. | [S][J][H] |
| File header: "contains coloured region segments" | D.4.2 | file header flags bit 3 (`0x08`); bits 4–7 reserved | Parsed (1.3). A stream that actually uses colour is rejected `unsupported` where colour appears (rows below). Whether the flag alone causes rejection is decided in 1.3 and recorded there. | [S][J][H] |
| Extended template (Amd 2) | 6.2.5.3 (template with 12 AT pixels), 7.4.6.2, 7.4.6.3 | generic region flags bit 4 `EXTTEMPLATE` (bits 5–7 reserved); used only when MMR = 0 and GBTEMPLATE = 0; then the AT flags field carries `GBATX1..12`/`GBATY1..12` | **In scope** (Plan §1, §10): parsed in 1.5, decoded in 3.3/3.4. | [S][H][L] |
| Region information: colour extension flag `COLEXTFLAG` (Amd 3) | 7.4.1 | region segment flags bit 3 (bits 0–2 external combination operator, bits 4–7 reserved); when set, the operator must be REPLACE | Rejected `unsupported` (1.4/1.5) | [S] |
| Page information: "might contain coloured segments" (Amd 3) | 7.4.8.5 | page flags bit 7 (`0x80`) | Parsed (1.4); jbig2dec refuses the page when it is set [J]. 1.4 decides whether the flag alone means `unsupported`, or only actual colour content. | [S][J][H] |
| Text region colour section (Amd 3) | 6.4.12; fields `SBCOLS`, `SBCOLSECTSIZE`, `SBFGCOLID` | via `COLEXTFLAG` | Rejected `unsupported` | [S] |
| Generic region colour (Amd 3) | 6.2; fields `GBCOLS`, `GBCOMBOP`, `GBFGCOLID` | via `COLEXTFLAG` | Rejected `unsupported` | [S] |
| Colour palette segment (Amd 3) | 6.8; segment type 54; fields `CPCOMPLEN`, `CPDEFCOLS`, `CPEXCOLS`, `CPNCOMP`, `CPNVALS` | type 54 | Rejected `unsupported` (1.5). 7.3.1 lets text and generic regions with COLEXTFLAG = 1 refer to type 54 segments, and a type 54 segment refers to nothing. | [S][L] |
| Segment header flag bit 7 | 7.2.3 | bits 0–5 type, bit 6 page association size, bit 7 retention-related | **Unresolved.** jbig2dec ignores bit 7. [S] names it "retained only by itself and extension segments", and its mask for it is wrong (`0b1000'00000`, a 9-bit literal). The ledger says the 2018 edition added flag bits to the segment header; whether bit 7 is new in 2018 or already in 2000 could not be established. Parse and keep it in 1.2; do not reject. | [S][J] |

**Open points for the text (re-check when available):**

* **Size of the extended-template AT field.** [S] notes that 7.4.6.3 announces a "32-byte
  field" for EXTTEMPLATE = 1 but shows only 24 bytes, and SerenityOS refuses such streams
  for that reason. hayro-jbig2 reads 12 pairs (24 bytes). Its nominal positions, in the
  order A1–A12, are (−2,0) (0,−2) (−2,−1) (−1,−2) (1,−2) (2,−1) (−3,0) (−4,0) (2,−2)
  (3,−1) (−2,−2) (−3,−1). Its context-bit order for A1–A12 is
  `[1, 13, 9, 14, 12, 5, 2, 3, 11, 4, 15, 10]`. With nominal positions, the extended
  template gives the same contexts as template 0 with its default AT pixels [H]. jbig2dec
  refuses any file whose header sets bit 2 [J]. **jbig2dec is therefore no oracle for the
  extended template, and the AT field size must come from the text.**
* **EXTTEMPLATE where the standard calls the generic procedure internally.** [S] notes that
  the parameter tables for the direct-coded symbol bitmap (Table 16), the pattern
  dictionary (Table 27) and Annex C do not list EXTTEMPLATE, and SerenityOS sets it to 0
  there. The spec should do the same and cite this note.
* **EXTTEMPLATE = 1 with GBTEMPLATE ≠ 0 or MMR = 1.** hayro-jbig2 ignores the bit in that
  case. The ledger's survey says the extended template is used only with MMR = 0 and
  GBTEMPLATE = 0. Whether the bit must be zero otherwise (reject as `malformed`) or is
  ignored decides the strict behaviour.

## 4. Annex H

* **H.1 — datastream example.** Shipped by jbig2dec as `annex-h.jbig2` (860 bytes, SHA-256
  above). Our walk [W] (not yet checked against the text): sequential organisation, file
  header declaring 3 pages, 21 segments.
  * Page 1 (64×56): a global symbol dictionary (segment 0, page 0), then a page symbol
    dictionary, an immediate lossless text region referring to both, an immediate lossless
    generic region, a pattern dictionary and an immediate lossless halftone region, then
    end of page. **All Huffman and MMR coded** (SDHUFF = SBHUFF = MMR = HDMMR = HMMR = 1).
  * Page 2 (64×56): the same segment types, **all arithmetic coded** (generic GBTEMPLATE 0
    with TPGDON = 1; symbol dictionary SDTEMPLATE 2; pattern HDTEMPLATE 3; halftone
    HTEMPLATE 1).
  * Page 3 (37×8): a global symbol dictionary (segment 16, page 0), a page symbol
    dictionary that imports it with **refinement/aggregation** (SDREFAGG = 1), and a text
    region with **refinement** (SBREFINE = 1, REFCORNER = TOPLEFT, one strip), then end of
    page and end of file.
  * Absent: refinement region segments (types 40–43), intermediate regions, end of stripe,
    code table segments, profiles, extensions, the extended template and colour.
  * Plan §8.1 and ledger task 6.6 use H.1 as the end-to-end test. Page bitmaps come from
    jbig2dec. Reference images "published with the stream" are not available until the
    text (or Annex K) is read.
* **H.2 — arithmetic coder test sequence.** 256 bits of source data (32 bytes) coded with a
  single context, giving 30 bytes ending `0xFF 0xAC`. The first 28 bytes equal the T.800
  `FLUSH` output. These values were checked in jpeg2000-lean@e8114f5 (`Spec/MQ.lean`,
  `t88Data`/`t88Encoded`), and the ledger's Gotchas carry the same note. Ported as a
  `#guard` in `JBIG2Spec/MQ.lean` (2.1) and tested in `Tests/MQ.lean` (2.9).

## 5. Segment types (7.3) and their handling

Numbers from [S] (`JBIG2Shared.h`), which match [J] and the [W] walk. Every other value is
reserved: 1.2 keeps it as a value of the enumeration, and 1.6 rejects it.

| Type | Name | 7.3.1 may refer to | Handling (task) |
|---|---|---|---|
| 0 | symbol dictionary | symbol dictionaries; at most 4 tables | Phase 5 (5.6) |
| 4 / 6 / 7 | intermediate / immediate / immediate lossless text region | symbol dictionaries; at most 8 tables (+ colour palettes if COLEXTFLAG) | Phase 5 (5.6); COLEXTFLAG → `unsupported` |
| 16 | pattern dictionary | nothing | Phase 6 (6.5) |
| 20 / 22 / 23 | intermediate / immediate / immediate lossless halftone region | exactly one pattern dictionary | Phase 6 (6.5) |
| 36 / 38 / 39 | intermediate / immediate / immediate lossless generic region | nothing (+ colour palettes if COLEXTFLAG) | Phase 3 (3.9, immediate); intermediate in 4.7 |
| 40 | intermediate generic refinement region | exactly one intermediate region | Phase 4 (4.7) |
| 42 / 43 | immediate / immediate lossless generic refinement region | zero, or one intermediate region (zero: refine the page area) | Phase 4 (4.7) |
| 48 | page information | nothing | 1.4, 3.9 |
| 49 | end of page | nothing | 1.4, 3.10 |
| 50 | end of stripe | nothing | 1.4, 3.9, 7.2 |
| 51 | end of file | nothing; never associated with a page | 1.4, 3.10 |
| 52 | profiles | nothing | parsed and kept (1.4) |
| 53 | tables (code table) | nothing | Phase 4 (4.6, 4.7) |
| 54 | colour palette | nothing | `unsupported` (1.5) |
| 62 | extension | any segment, unless the extension type says otherwise | skipped unless "necessary", then `unsupported` (1.4) |

Other rules from 7.3.1 and 7.3.2, quoted by [S]:

* 7.3.1: an intermediate region segment may be referred to by at most one non-extension
  segment.
* 7.3.2: every region segment, and every page information, end of page and end of stripe
  segment, has a non-zero page association. End of file has page 0. A segment of page 0
  refers only to page-0 segments. A segment of page *p* refers only to page-0 segments or
  segments of page *p*.

[S] also notes that 8.2 treats "immediate" and "immediate lossless" the same way: only
intermediate and immediate regions differ.

**Known producer deviations** (for `docs/deviations-from-spec.md`, task 7.4) [S]:

* The `042_*` and `amb_*` streams of the Power JBIG2 suite give their end-of-file segment a
  page association, which 7.3.2 forbids.
* `042_11.jb2` sets refinement Huffman-table bits in 7.4.3.1.2 while SBREFINE = 0.

Both SerenityOS and hayro-jbig2 accept these streams under a "quirks" or lenient switch.

## 6. PDF embedding (ISO 32000 §7.4.7, the `JBIG2Decode` filter)

ISO 32000-1 §7.4.7 was read in full by the wave-0 survey [L]. ISO 32000-2 has **not** been
read: every PDF host tried is blocked (§1.1). PDF 1.7 §3.3.6 is the same clause; [S] quotes
it. Paraphrase:

* PDF uses only the **embedded organisation** (Annex D.3). The JBIG2 file header, end-of-page
  segments and the end-of-file segment are not used. They are to be removed before the
  data is put in a PDF stream.
* Each `JBIG2Decode` image stream holds the segments of **one page**. Its page association
  should be 1.
* Segments associated with page 0 (shared symbol dictionaries, tables and so on) may sit in
  a separate stream named by **`/JBIG2Globals`** in the filter's `/DecodeParms`. Several
  images may share one globals stream. The decoder reads the globals' segments before the
  image's own segments.
* The filter is **not allowed in inline images**.
* The decoded image always has **one bit per sample**.

**What the PDF clause does not say** [L], and how the project handles it:

* **The black/white convention.** JBIG2 codes black as 1. A PDF 1-bit image sample of 0 is
  black under the default `/Decode`. Readers invert the decoded bits. This is reader
  practice, not text. It is checked against two readers (Plan §10, M7), and the helper
  lives in 7.1 / `JBIG2/Image.lean`.
* **Regions of unknown length** (7.2.7) and **striped pages of unknown height** (7.4.8.6,
  7.4.10) inside a PDF stream. Nothing in the PDF clause forbids or permits them, so the
  JBIG2 rules apply unchanged.
* **A stream that wrongly carries a file header.** jbig2dec accepts it in embedded mode and
  warns [J]. pdf.js keeps such a file in its tests (`jbig2_file_header.pdf`, Plan §9).
  Whether the strict decoder accepts it is decided by the PDF corpus (7.4).
* **End-of-page segments present anyway.** SerenityOS rejects them in embedded mode [S].
  The same triage applies.
* **More than one page in a stream, a page number other than 1, and page dimensions that
  differ from the image dictionary's `/Width`/`/Height`.** The adapter re-validates the
  dimensions against the dictionary (Plan §9). Mismatches are triaged in 7.4.

## 7. When the text becomes available

1. Fetch the 2018 PDF (inside the software ZIP if [S] is right). Keep it in a scratch
   directory, never in the repository, and record its SHA-256 and size in §1.
2. Re-check every row tagged [S], [J], [H], [L] or [W] above. Settle the three open points
   of §3 and the segment header bit 7, and name the colour palette subclause and Annexes F,
   G, I and J.
3. Update the ledger's Gotchas if any clause number cited there changes.
