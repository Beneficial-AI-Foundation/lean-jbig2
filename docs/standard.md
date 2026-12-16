# The standard: which text, which clause, which module

This page records which text of ITU-T T.88 the specification (`JBIG2Spec/`) follows, where
each clause and annex lands in the code, what the 2018 edition added and how the project
treats it, what Annex H contains, and what the PDF standard says about embedded JBIG2
streams. Keep the 2018 reference PDF local under its own terms. The
[specification audit](spec-audit.md) tracks acquisition and review.

## 1. Edition followed and provenance

**Acquired 2026-12-16.** The cover identifies T.88 (08/2018). The history on
page i lists edition 2.0, approved 2018-08-29, identifier `11.1002/1000/13688`.
Use the cover and history, since the metadata title still says 02/2000.
The clause map was reconciled at revision `113e508` with the printed contents,
procedures and annexes of T.88 (08/2018), also identified as ISO/IEC 14492:2019.
Printed page numbers below refer to this edition. Add 12 for one-based
PDF pages in the main text. The linked audits identify the reviewed
revisions, diagrams, formulas, Lean declarations and reproducible tests.
They supersede earlier secondary-source caveats in implementation notes.

### 1.1 Verified downloads

| Reference | Bytes | SHA-256 |
|---|---:|---|
| [ITU package](https://www.itu.int/rec/T-REC-T.88-201808-I/en) | 7,952,601 | `e2a3c458c4d28d5a835c0815fd9b23e197dbc1b83fe81d8e8d8b2ac413d8f22f` |
| `docs/ITU-T_T_88__08_2018.pdf` | 4,560,796 | `dff16153d2b959d78e0018bfc0a054bd4ba136b0a156021b03e4743bfa6af2d6` |
| Annex K `JBIG2_ConformanceData-A20180829.zip` | 122,149 | `fe3de9056d94b20db3a6ab17032c621a7f05b6ecb1db84b4b58d0825fd6b7033` |
| Annex K `JBIG2_SampleSoftware-A20180829.zip` | 504,199 | `c9e7fc74d4792653de258be4f77c05d639ced4518dd57cc5a6ddfda541e2d181` |
| [Adobe PDF 1.7 / ISO 32000-1](https://opensource.adobe.com/dc-acrobat-sdk-docs/pdfstandards/PDF32000_2008.pdf) | 22,491,828 | `9de0ca9e8570d6209e8bd48a355be8eb6ec376acfc3fc3ae97cd8730351417ff` |
| [ITU-T T.6 (1988)](https://www.itu.int/rec/dologin_pub.asp?lang=e&id=T-REC-T.6-198811-I!!PDF-E&type=items) | 112,837 | `8ccbe2d203e03ee2ac37478d50d2d946bab49dfb45376eb0f773009d183a7767` |

Run `python3 -I scripts/fetch-t88.py` to install or verify the local reference.
The ITU package and PDF matched the independent hashes in the script. The notice
on page ii requires prior written permission for reproduction. Keep the PDF local
to the checkout. The bundled software has a separate ICT Link notice.

The archive and Adobe download are cached in `.lake/references/`. The 26 Annex K
files (10 streams and 16 bitmaps) passed ZIP integrity checks and are extracted
in `corpus/files/t88-annex-k/` by `scripts/fetch-corpus.py`. The manifest pins the ITU package, the nested
conformance archive and each extracted test file. The sample software was
not executed. The PDF Association returned HTTP 403 for
ISO 32000-2 and the candidate Adobe PDF 2.0 URL returned HTTP 404.

### 1.2 Secondary sources actually read (all via GitHub, 2026-12-16)

| Tag | Source | Pinned commit | What it gave |
|---|---|---|---|
| [S] | SerenityOS `Userland/Libraries/LibGfx/ImageFormats/JBIG2Loader.cpp`, `JBIG2Shared.h` (BSD-2-Clause) | `5ed6498235ddb6ef5aef8a80a5f0d3863b70e0e5` | 2018 clause, table and figure numbers quoted in comments, segment type numbers, flag bit positions, the reference rules of 7.3.1 and 7.3.2, quoted |
| [J] | jbig2dec `jbig2.c`, `jbig2_segment.c`, `jbig2_page.c` (AGPL, read only, nothing copied) | `27817ffbb6aa4ba9d3ef4601538c1f83a74de5b9` | 2000-edition clause numbers in comments, how a widely deployed decoder treats the Amd 2 and Amd 3 bits |
| [H] | hayro-jbig2 `src/file.rs`, `segment.rs`, `page_info.rs`, `decode/generic.rs`, `CHANGELOG.md` (Apache-2.0 OR MIT) | `82b252bc7431a7ba9e196620ae2a278d33e8905d` | extended-template header layout (12 AT pixels) and nominal positions, file and page flag bits |
| [W] | our own segment walk of jbig2dec's `annex-h.jbig2` (860 bytes, SHA-256 `72f995d9ca340913d0558ce49ea61226c6c6e423b28a63111d537455e944fdcb`) | jbig2dec commit above | the contents of Annex H.1 (§4) |
| [L] | the ledger's wave-0 survey (Gotchas, "From the wave-0 survey of sources") | — | ITU page contents, Amd 2 field names, ISO 32000-1 §7.4.7 (read in full by that survey) |

These pins document the original comparison sources. The evidence column
below points to primary-text checks. A difference from another decoder
alone does not establish a defect.

## 2. Clause / annex → Plan §3 stage → module

Stages follow [Plan §3](../Plan.md). Numbers after modules are task IDs.
`JBIG2Spec/` contains the specification and proofs, `JBIG2/` the production
decoder and `JBIG2Encode/` the reference encoders. A dagger marks a module
named by a ledger task outside the original Plan §12 list.

### Scope and conventions

* Introduction 0.1–0.2 and clauses 1–3 (pp. v–x, 1–3) cover bilevel
  images and multipage files, including lossy, lossless and progressive
  coding. The decoder returns final page pixels. T.6 (1988) supplies
  the [MMR procedures](audit/mmr.md). T.45 concerns excluded colour
  coding. ISO/IEC 8859-1 and 10646 concern [comments](audit/profile.md#extensions).
* Clauses 4–5 (pp. 3–12) define names, operators, bit and byte order,
  integer syntax, array indices and bitmap coordinates. See
  [byte readers](../JBIG2/Bytes.lean), [header fields](audit/syntax.md)
  and [pixel conventions](audit/bitmap.md). Bits within encoded bytes
  generally run MSB first. Long-form retention flags explicitly start
  at the low bit. Pixel (0,0) is top left. The project uses the typical 1 = black interpretation (5.6 Note 1).
* Clause 6.1 (p. 13) permits unused parameters to be unspecified and
  leaves decoder behavior on violations of stream restrictions undefined.
  Explicit field restrictions still apply to producers. Both presets
  recover selected malformed streams. The [API](api.md) describes the
  switches and budgets. Success does not certify stream conformance.

### Clause 6 — decoding procedures

| Clause (2018) | Content | Stage | Modules (task) | Audit |
|---|---|---|---|---|
| 6.2 (6.2.2 parameters, 6.2.5 arithmetic, 6.2.5.2 coding order and edges, 6.2.5.3 fixed templates, Figures 3–6, 6.2.5.4 AT window, Figure 7, 6.2.5.5–7 prediction, skip and bitmap) | generic region decoding procedure | Generic | [`JBIG2Spec/Generic.lean`](../JBIG2Spec/Generic.lean) (3.3), [`JBIG2/Generic.lean`](../JBIG2/Generic.lean) (3.4), [`JBIG2Encode/Generic.lean`](../JBIG2Encode/Generic.lean) (3.5), [`JBIG2Spec/GenericEquiv.lean`](../JBIG2Spec/GenericEquiv.lean) (3.6), [`JBIG2Spec/GenericRoundTrip.lean`](../JBIG2Spec/GenericRoundTrip.lean) (3.5) | [Bitmap](audit/bitmap.md) |
| 6.2.6 | MMR (T.6) coding inside JBIG2 | Mmr | [`JBIG2Spec/Mmr.lean`](../JBIG2Spec/Mmr.lean), [`JBIG2Encode/Mmr.lean`](../JBIG2Encode/Mmr.lean) (3.7), [`JBIG2/Mmr.lean`](../JBIG2/Mmr.lean), [`JBIG2Spec/MmrEquiv.lean`](../JBIG2Spec/MmrEquiv.lean) (3.8) | [MMR](audit/mmr.md) |
| 6.2.7 | Generic foreground colour ID | — | Excluded at region flags (§3) | [Profiles and scope](audit/profile.md) |
| 6.3 (6.3.2, 6.3.5.3–5 templates and prediction, 6.3.5.6 decoding incl. TPGRON) | generic refinement region decoding procedure | Refine | [`JBIG2Spec/Refine.lean`](../JBIG2Spec/Refine.lean) (4.1), [`JBIG2/Refine.lean`](../JBIG2/Refine.lean) (4.2), [`JBIG2Encode/Refine.lean`](../JBIG2Encode/Refine.lean), [`JBIG2Spec/RefineRoundTrip.lean`](../JBIG2Spec/RefineRoundTrip.lean) (4.3), [`JBIG2Spec/RefineEquiv.lean`](../JBIG2Spec/RefineEquiv.lean) (4.4) | [Bitmap](audit/bitmap.md) |
| 6.4 (6.4.2, 6.4.5 procedure, 6.4.6 strip delta T, 6.4.7 first S, 6.4.8 subsequent S, 6.4.9 T, 6.4.10 symbol ID, 6.4.11 instance bitmap, 6.4.11.1–5 refinement deltas and size) | text region decoding procedure | Text | [`JBIG2Spec/Text.lean`](../JBIG2Spec/Text.lean) (5.1), [`JBIG2/Text.lean`](../JBIG2/Text.lean) (5.3), [`JBIG2Encode/Text.lean`](../JBIG2Encode/Text.lean) (5.5), [`JBIG2Spec/TextEquiv.lean`](../JBIG2Spec/TextEquiv.lean) (5.7) | [Text](audit/text.md) |
| 6.4.12 | colour section of a text region (Amd 3) | — | rejected `unsupported` (§3) | [Profiles and scope](audit/profile.md) |
| 6.5 (6.5.2, 6.5.5 procedure, 6.5.6 delta height, 6.5.7 delta width, 6.5.8 symbol bitmap: 6.5.8.1 direct, 6.5.8.2 refinement/aggregate with 6.5.8.2.1–4, 6.5.9 height-class collective bitmap, 6.5.10 export) | symbol dictionary decoding procedure | SymbolDict | [`JBIG2Spec/SymbolDict.lean`](../JBIG2Spec/SymbolDict.lean) (5.2), [`JBIG2/SymbolDict.lean`](../JBIG2/SymbolDict.lean) (5.4), [`JBIG2Encode/SymbolDict.lean`](../JBIG2Encode/SymbolDict.lean) (5.5), [`JBIG2Spec/SymbolDictEquiv.lean`](../JBIG2Spec/SymbolDictEquiv.lean) (5.8) | [Symbols](audit/symbol.md) |
| 6.6 (6.6.2, 6.6.5, 6.6.5.1 skip bitmap HSKIP, 6.6.5.2 rendering the patterns) | halftone region decoding procedure | Halftone | [`JBIG2Spec/Halftone.lean`](../JBIG2Spec/Halftone.lean) (6.1), [`JBIG2/Halftone.lean`](../JBIG2/Halftone.lean) (6.2), [`JBIG2Encode/Halftone.lean`](../JBIG2Encode/Halftone.lean) (6.3), [`JBIG2Spec/HalftoneEquiv.lean`](../JBIG2Spec/HalftoneEquiv.lean) (6.4) | [Patterns](audit/pattern.md) |
| 6.7 (6.7.2, 6.7.5) | pattern dictionary decoding procedure | PatternDict | [`JBIG2Spec/PatternDict.lean`](../JBIG2Spec/PatternDict.lean) (6.1), [`JBIG2/PatternDict.lean`](../JBIG2/PatternDict.lean) (6.2) | [Patterns](audit/pattern.md) |
| 6.8 | colour palette decoding (Amd 3) | — | rejected `unsupported` (§3) | [Profiles and scope](audit/profile.md) |

### Clause 7 — control decoding procedure and segment syntax

| Clause (2018) | Content | Stage | Modules (task) | Audit |
|---|---|---|---|---|
| 7.1 | general description: the control procedure | Page / Decode | [`JBIG2/Decode.lean`](../JBIG2/Decode.lean) (3.10, completed in 7.2), [`JBIG2Spec/Decode.lean`](../JBIG2Spec/Decode.lean) (8.1) | [Syntax](audit/syntax.md) |
| 7.2 (7.2.2 number, 7.2.3 flags, 7.2.4 referred-to count and retention, 7.2.5 referred-to numbers, 7.2.6 page association, 7.2.7 data length, incl. the unknown-length value) | segment header syntax | Segment | [`JBIG2/Segment.lean`](../JBIG2/Segment.lean) (1.2), [`JBIG2Encode/Segment.lean`](../JBIG2Encode/Segment.lean), [`JBIG2Spec/SegmentRoundTrip.lean`](../JBIG2Spec/SegmentRoundTrip.lean) (1.7) | [Syntax](audit/syntax.md) |
| 7.3 (7.3.1 rules for segment references, 7.3.2 rules for page associations) | segment types and their reference rules | Segment, Structure | type enumeration in [`JBIG2/Segment.lean`](../JBIG2/Segment.lean) (1.2), rules in [`JBIG2/Structure.lean`](../JBIG2/Structure.lean) (1.6) | [Syntax](audit/syntax.md) |
| 7.4.1 | region segment information field (17 bytes) | Segment | [`JBIG2/Region.lean`](../JBIG2/Region.lean) (1.4) | [Page](audit/page.md) |
| 7.4.2 (7.4.2.1.1–6 header, 7.4.2.2 decoding) | symbol dictionary segment | SymbolDict | [`JBIG2/SegmentData.lean`](../JBIG2/SegmentData.lean) (1.5), [`JBIG2/SymbolSegment.lean`](../JBIG2/SymbolSegment.lean)† (5.6) | [Symbols](audit/symbol.md) |
| 7.4.3 (7.4.3.1.1–6 header and selectors, 7.4.3.1.7 symbol ID Huffman table, 7.4.3.2 decoding) | text region segment | Text | [`JBIG2/SegmentData.lean`](../JBIG2/SegmentData.lean) (1.5), [`JBIG2/TextSegment.lean`](../JBIG2/TextSegment.lean)† (5.6) | [Text](audit/text.md) |
| 7.4.4 (7.4.4.1.1–4, 7.4.4.2) | pattern dictionary segment | PatternDict | [`JBIG2/SegmentData.lean`](../JBIG2/SegmentData.lean) (1.5), [`JBIG2/HalftoneSegment.lean`](../JBIG2/HalftoneSegment.lean)† (6.5) | [Patterns](audit/pattern.md) |
| 7.4.5 (7.4.5.1.1–3, 7.4.5.2) | halftone region segment | Halftone | [`JBIG2/SegmentData.lean`](../JBIG2/SegmentData.lean) (1.5), [`JBIG2/HalftoneSegment.lean`](../JBIG2/HalftoneSegment.lean)† (6.5) | [Patterns](audit/pattern.md) |
| 7.4.6 (7.4.6.1 header, 7.4.6.2 flags, 7.4.6.3 AT flags, 7.4.6.4 decoding) | generic region segment | Generic | [`JBIG2/SegmentData.lean`](../JBIG2/SegmentData.lean) (1.5), [`JBIG2/GenericSegment.lean`](../JBIG2/GenericSegment.lean)† (3.9) | [Bitmap](audit/bitmap.md) |
| 7.4.7 (7.4.7.2 flags, 7.4.7.3 AT flags, 7.4.7.4 reference bitmap selection, 7.4.7.5 decoding) | generic refinement region segment | Refine | [`JBIG2/SegmentData.lean`](../JBIG2/SegmentData.lean) (1.5), [`JBIG2/RefineSegment.lean`](../JBIG2/RefineSegment.lean)† (4.7) | [Bitmap](audit/bitmap.md) |
| 7.4.8 (7.4.8.5 page segment flags, 7.4.8.6 striping) | page information segment (19 bytes) | Page | [`JBIG2/PageInfo.lean`](../JBIG2/PageInfo.lean) (1.4), [`JBIG2/Page.lean`](../JBIG2/Page.lean) (3.9) | [Page](audit/page.md) |
| 7.4.9 | end of page (empty) | Page | [`JBIG2/PageInfo.lean`](../JBIG2/PageInfo.lean) (1.4) | [Page](audit/page.md) |
| 7.4.10 | end of stripe (one 4-byte Y coordinate) | Page | [`JBIG2/PageInfo.lean`](../JBIG2/PageInfo.lean) (1.4), [`JBIG2/Page.lean`](../JBIG2/Page.lean) (3.9, 7.2) | [Page](audit/page.md) |
| 7.4.11 | end of file (empty) | File | [`JBIG2/PageInfo.lean`](../JBIG2/PageInfo.lean) (1.4) | [File](audit/file.md) |
| 7.4.12 | profiles | Segment | [`JBIG2/PageInfo.lean`](../JBIG2/PageInfo.lean) reads IDs, control discards them (1.4) | [Profiles and scope](audit/profile.md) |
| 7.4.13 | code table segment (data per B.2) | Huffman | [`JBIG2/Huffman.lean`](../JBIG2/Huffman.lean) (4.6), [`JBIG2/Decode.lean`](../JBIG2/Decode.lean) (4.7) | [Huffman](audit/huff.md) |
| 7.4.14 | extension segment | Segment | [`JBIG2/PageInfo.lean`](../JBIG2/PageInfo.lean) skips optional unknowns, rejects necessary unknowns (1.4) | [Profiles and scope](audit/profile.md) |
| 7.4.15 (7.4.15.1 single-byte, 7.4.15.2 multi-byte coded comment) | the comment extensions | Segment | [`JBIG2/PageInfo.lean`](../JBIG2/PageInfo.lean) skips bodies (1.4) | [Profiles and scope](audit/profile.md) |
| 7.4.16 (7.4.16.1.1–4 flags, components, length and count, 7.4.16.2 decoding) | Colour palette segment (type 54) | — | [`JBIG2/SegmentData.lean`](../JBIG2/SegmentData.lean) and [`JBIG2/Decode.lean`](../JBIG2/Decode.lean) reject it (1.5) | [Profiles and scope](audit/profile.md) |

### Clauses 8–11 and annexes

| Clause / annex | Content | Stage | Modules (task) | Audit |
|---|---|---|---|---|
| 8.1 | decoder model (page and auxiliary buffers) | Page | [`JBIG2/Page.lean`](../JBIG2/Page.lean) (3.9) | [Page](audit/page.md) |
| 8.2 | page image composition, initialization (steps 1–3), the five operators, default pixel, override rule, intermediate vs immediate regions (step 5 a–e) | Page | [`JBIG2/Bitmap.lean`](../JBIG2/Bitmap.lean), [`JBIG2Spec/Bitmap.lean`](../JBIG2Spec/Bitmap.lean) (3.1), [`JBIG2/Combine.lean`](../JBIG2/Combine.lean)†, [`JBIG2Spec/CombineEquiv.lean`](../JBIG2Spec/CombineEquiv.lean)† (3.2), [`JBIG2/Page.lean`](../JBIG2/Page.lean) (3.9) | [Page](audit/page.md) |
| 9–11 (informative) | Encoding, control encoding and page break-up | Encode | [`JBIG2Encode/Encode.lean`](../JBIG2Encode/Encode.lean), [`JBIG2Encode/File.lean`](../JBIG2Encode/File.lean), [`JBIG2Spec/RoundTrip.lean`](../JBIG2Spec/RoundTrip.lean) (8.5) | [Profiles and scope](audit/profile.md) |
| Annex A (A.1–3) | arithmetic integer decoding (`IAx`: IADH, IADW, IAEX, IAAI, IADT, IAFS, IADS, IAIT, IARI, IARDW, IARDH, IARDX, IARDY) and `IAID` | IntDecode | [`JBIG2Spec/IntCode.lean`](../JBIG2Spec/IntCode.lean), [`JBIG2Encode/IntCode.lean`](../JBIG2Encode/IntCode.lean) (2.6), [`JBIG2/IntDecode.lean`](../JBIG2/IntDecode.lean) (2.7), [`JBIG2Spec/IntCodeRoundTrip.lean`](../JBIG2Spec/IntCodeRoundTrip.lean), [`JBIG2Spec/IntCodeEquiv.lean`](../JBIG2Spec/IntCodeEquiv.lean) (2.8) | [Integers](audit/integer.md) |
| Annex B (B.1 table model, B.2 code table segment data, B.2.1–B.2.3, B.3 code assignment, B.4 decoding, B.5 the standard tables B.1–B.15) | Huffman tables | Huffman | [`JBIG2Spec/Huffman.lean`](../JBIG2Spec/Huffman.lean), [`JBIG2Spec/HuffmanTables.lean`](../JBIG2Spec/HuffmanTables.lean) (4.5), [`JBIG2/Huffman.lean`](../JBIG2/Huffman.lean), [`JBIG2Encode/Huffman.lean`](../JBIG2Encode/Huffman.lean), [`JBIG2Spec/HuffmanEquiv.lean`](../JBIG2Spec/HuffmanEquiv.lean) (4.6) | [Huffman](audit/huff.md) |
| Annex C (C.1–5) | grey-scale image decoding (Gray-coded bit planes) | Halftone | [`JBIG2Spec/GrayScale.lean`](../JBIG2Spec/GrayScale.lean)† (6.1), [`JBIG2/Halftone.lean`](../JBIG2/Halftone.lean) (6.2) | [Patterns](audit/pattern.md) |
| Annex D (D.1 sequential, D.2 random access, D.3 embedded, D.4.1 ID string, D.4.2 flags, D.4.3 page count) | file formats | File | [`JBIG2/File.lean`](../JBIG2/File.lean) (1.3), [`JBIG2/EmbeddedOrder.lean`](../JBIG2/EmbeddedOrder.lean) (8.6o) | [File](audit/file.md) |
| Annex E (E.1–2 encoding, E.3 decoding, E.3.7 reset statistics, E.3.8 retain statistics between symbol dictionaries) | arithmetic coding (MQ) | MQ | [`JBIG2Spec/MQ.lean`](../JBIG2Spec/MQ.lean) (2.1), [`JBIG2Encode/MQ.lean`](../JBIG2Encode/MQ.lean) (2.2), [`JBIG2/MQ.lean`](../JBIG2/MQ.lean) (2.3), [`JBIG2Spec/MQRoundTrip.lean`](../JBIG2Spec/MQRoundTrip.lean) (2.4), [`JBIG2Spec/MQEquiv.lean`](../JBIG2Spec/MQEquiv.lean), [`JBIG2Spec/MQTable.lean`](../JBIG2Spec/MQTable.lean) (2.5) | [MQ](audit/mq.md) |
| Annex F, Tables F.1–8 | Profiles | Segment | [`JBIG2/PageInfo.lean`](../JBIG2/PageInfo.lean) reads declarations. No profile validation or certification | [Profiles and scope](audit/profile.md) |
| Annex G, Figures G.1–3 | Software arithmetic-decoder conventions | MQ | [`JBIG2Spec/MQ.lean`](../JBIG2Spec/MQ.lean) alternative `decodeG` | [MQ](audit/mq.md) |
| Annex H (H.1, H.2) | Example stream and arithmetic sequence | Tests | [`Tests/AnnexH.lean`](../Tests/AnnexH.lean), [`Tests/MQ.lean`](../Tests/MQ.lean) (§4) | [H.1](annex-h-audit.md), [H.2](audit/mq.md) |
| Annex I, I.1–2 | Patent list and contacts | — | No decoding step or legal assessment | [Profiles and scope](audit/profile.md) |
| Annex J, J.1–2 | Example encoding methods and references | — | No required encoding algorithm | [Profiles and scope](audit/profile.md) |
| Annex K, K.1–3 | Conformance data and sample software | Corpus | [`corpus/manifest.json`](../corpus/manifest.json) (0.6), [`Tests/AnnexK.lean`](../Tests/AnnexK.lean) | [Inventory](audit/profile.md#annex-k-inventory-and-discrepancies), [TT2–7](annex-k-audit.md) |

Annexes A–F form part of the standard. G–K are informative. The bibliography
on p. 165 supplies background. Clauses 9–11 (pp. 85–88) and Annex J
do not require a particular encoder or page decomposition.

## 3. What the 2018 edition added to the 02/2000 text

The history on p. i records Amendments 1 and 2 (2003-06-29) and
3 (2011-05-14). The original survey [S][L] associates them with
encoding examples, the extended template and colour respectively.
The following decisions follow the consolidated edition. Dating the
introduction of individual bits is unnecessary for decoding.

### Declarations and effective templates

* **D.4.2.** File byte 8 selects sequential (bit 0 set) or random
  access. Bit 1 set omits the page count, giving a 9-byte header
  instead of 13. Bits 4–7 are reserved zero. Producers must set bit 2
  for twelve adaptive pixels and bit 3 for coloured region segments.
  Neither converse is required. `FileHeader.extTemplates` and `colour`
  preserve the declarations. Both presets accept a bilevel file with
  flags `09` hex and tolerate a missing declaration, including bit 2
  when a region uses twelve adaptive pixels. Embedded streams lack
  this header. See the [file audit](audit/file.md#extended-templates).
* **6.2.5.3 and 7.4.6.2.** Region flags bit 4 is EXTTEMPLATE.
  `GenericFlags.effectiveExt` selects it only for arithmetic template
  zero (`10` or `18` hex). Both presets preserve the raw flag and
  ignore it otherwise, including MMR `11` and `19` hex. Bits 5–7
  remain reserved. After reading a complete header the decoder
  checks the separate MMR restrictions in 7.4.4–6. GBTEMPLATE,
  HDTEMPLATE and HTEMPLATE must be zero in their respective MMR
  modes, as must HENABLESKIP. Violations are `malformed` at the
  flag byte. [`Tests/SegmentData.lean`](../Tests/SegmentData.lean) covers the 12 generic, 3 pattern
  and 70 halftone invalid combinations. See the
  [flag recheck](audit/mmr.md#flag-and-corpus-recheck).
* **7.4.6.3.** Despite the 32-byte statement on p. 73, Figure 50,
  byte indices 0–23 on pp. 73–74 and Tables 5 and 37 give **24 bytes**
  for twelve signed x,y pairs. Both `parseGenericRegionHeader` and
  `unknownAtBytes` use that layout, giving 42 bytes before coded data.
  [Figure 3(b) and Table 5](audit/bitmap.md#exttemplate-findings)
  give nominal A1–A12 at (−2,0) (0,−2) (−2,−1) (−1,−2) (1,−2)
  (2,−1) (−3,0) (−4,0) (2,−2) (3,−1) (−2,−2) (−3,−1).
  The context bits in that order are `1,13,9,14,12,5,2,3,11,4,15,10`.
  At nominal positions these reproduce ordinary template zero.
  [H] agrees on layout. [J] rejects file bit 2 and cannot check this case.
* **Internal calls.** Tables 16, 27 and C.4 (pp. 37, 46, 104) omit
  EXTTEMPLATE and supply at most four AT pairs. Direct symbols,
  patterns and gray-scale planes therefore use ordinary templates.
  Table 27 derives (−HDPW,0) directly, without truncating to a signed byte.

### Colour boundary

| Clause | Meaning | Bilevel decoder |
|---|---|---|
| 7.4.1.5 | Region flag bit 3 COLEXTFLAG requires REPLACE in bits 0–2. Bits 4–7 are reserved. | `0C` hex is `unsupported`. `08` hex violates the operator rule and is `malformed`. |
| 7.4.8.5 | Page bit 7 changes the background to transparent. | `unsupported` even without a coloured region |
| 6.2.7 | GBCOLS, GBCOMBOP, four-byte foreground ID GBFGCOLID | Refused at the region flag |
| 6.4.12 | SBCOLS and SBCOLSECTSIZE select a T.45 section for per-instance SBFGCOLID values. | Refused at the region flag |
| 6.8, Tables 28–30, 7.4.16 | Palette continuation, components, size and count supplement 32 default colours. Parameters include CPCOMPLEN, CPDEFCOLS, CPEXCOLS, CPNCOMP and CPNVALS. | Type 54 dispatch is `unsupported`. The graph rejects references to palettes (`refColour`), including from extensions. |

See the [colour audit](audit/profile.md#colour-boundary) for check order
and scope. Segment header bit 7 concerns retention (§5).

## 4. Annex H

* **H.1 — datastream example.** Shipped by jbig2dec as `annex-h.jbig2` (860 bytes, SHA-256
  above). Our walk [W] (bytes checked against the printed listing on pp. 129–130): sequential organisation, file
  header declaring 3 pages, 21 segments.
  * Page 1 (64×56): a global symbol dictionary (segment 0, page 0), then a page symbol
    dictionary, an immediate lossless text region referring to both, an immediate lossless
    generic region, a pattern dictionary and an immediate lossless halftone region, then
    end of page. **All Huffman and MMR coded** (SDHUFF = SBHUFF = MMR = HDMMR = HMMR = 1).
  * Page 2 (64×56): the same segment types, **all arithmetic coded** (generic GBTEMPLATE 0
    with TPGDON = 1, symbol dictionary SDTEMPLATE 2, pattern HDTEMPLATE 3, halftone
    HTEMPLATE 1).
  * Page 3 (37×8): a global symbol dictionary (segment 16, page 0), a page symbol
    dictionary that imports it with **refinement/aggregation** (SDREFAGG = 1), and a text
    region with **refinement** (SBREFINE = 1, REFCORNER = TOPLEFT, one strip), then end of
    page and end of file.
  * Absent: refinement region segments (types 40, 42, 43), intermediate regions, end of stripe,
    code table segments, profiles, extensions, the extended template and colour.
  * Plan §8.1 and ledger task 6.6 use H.1 as the end-to-end test. All three pages match
    the official figures H.1 and H.5 and TT1 reconstruction pixels. See the [Annex H comparison](annex-h-audit.md) and
    [Annex K findings](annex-k-audit.md) for the differences in the attachments.
* **H.2 — arithmetic coder test sequence.** A single context codes
  256 source bits into 30 bytes ending in `FF AC`. The first 28 agree
  with the T.800 FLUSH comparison from jpeg2000-lean@e8114f5.
  [`Tests/MQ.lean`](../Tests/MQ.lean) checks the sequence. The [MQ trace](audit/mq.md)
  reconciles an omitted `00` at EC 106 and compares both Annex E and
  Annex G states through all decisions.

### Cross-check against Annex K

The [inventory](audit/profile.md#annex-k-inventory-and-discrepancies)
compares all twelve reconstruction BMPs to original pixels. All agree.
[`Tests/AnnexK.lean`](../Tests/AnnexK.lean) separately tests the ten attached streams.

| Stream | Decoder result and evidence |
|---|---|
| TT1 | [Two changed symbol code bytes](annex-h-audit.md) compared to H.1. Truncated text at offset 179. |
| TT2–7 | [First dictionary traces](annex-k-audit.md) show truncated MMR at 68 in TT2 and malformed negative export runs at 91, 91, 86, 85 and 91 respectively in TT3–7. |
| TT8 | Unsupported page flags `81` hex at 40. The colour example also omits file bit 3 and uses OR with COLEXTFLAG. |
| TT9–10 | Both match the 1728×2339 reconstructions. TT9 flags `01` select MMR despite the Huffman label. TT10 uses arithmetic coding. |

## 5. Segment types (7.3) and their handling

The 22 defined numbers follow 7.3. The header preserves other six-bit
values as reserved and validation rejects them. Section 8.2 treats both
immediate variants alike for placement. An intermediate region stays
in the auxiliary store.

| Type | Name | 7.3.1 may refer to | Handling (task) |
|---|---|---|---|
| 0 | symbol dictionary | symbol dictionaries, at most 4 tables | Phase 5 (5.6) |
| 4 / 6 / 7 | intermediate / immediate / immediate lossless text region | symbol dictionaries, at most 8 tables (+ colour palettes if COLEXTFLAG) | Phase 5 (5.6), COLEXTFLAG → `unsupported` |
| 16 | pattern dictionary | nothing | Phase 6 (6.5) |
| 20 / 22 / 23 | intermediate / immediate / immediate lossless halftone region | exactly one pattern dictionary | Phase 6 (6.5) |
| 36 / 38 / 39 | intermediate / immediate / immediate lossless generic region | nothing (+ colour palettes if COLEXTFLAG) | Phase 3 (3.9, immediate), intermediate in 4.7 |
| 40 | intermediate generic refinement region | exactly one intermediate region | Phase 4 (4.7) |
| 42 / 43 | immediate / immediate lossless generic refinement region | zero, or one intermediate region (zero: refine the page area) | Phase 4 (4.7) |
| 48 | page information | nothing | 1.4, 3.9 |
| 49 | end of page | nothing | 1.4, 3.10 |
| 50 | end of stripe | nothing | 1.4, 3.9, 7.2 |
| 51 | end of file | nothing, never associated with a page | 1.4, 3.10 |
| 52 | profiles | nothing | [`JBIG2/PageInfo.lean`](../JBIG2/PageInfo.lean) reads IDs, control discards them (1.4) |
| 53 | tables (code table) | nothing | Phase 4 (4.6, 4.7) |
| 54 | colour palette | nothing | `unsupported` (1.5) |
| 62 | extension | any segment, unless the extension type says otherwise | skipped unless "necessary", then `unsupported` (1.4) |

### Reference graph and retention

* **7.1–7.3.** Numbers increase in logical order. Targets must exist
  and be earlier. Reference widths depend on the current number, one
  byte through 256, two through 65536, four thereafter. Each intermediate
  region may have at most one non-extension consumer. Refinement
  consumes that input even when a retention bit is set.
  Regions, page information, end of page and end of stripe need nonzero
  associations. Global consumers can use only global targets. Page *p*
  can use global or same-page targets.
* **7.2.3–4.** Header bits 0–5 select type, bit 6 page association
  width, bit 7 deferred non-retain. The last promises self retention
  followed only by contiguous attached extensions naming this target
  alone, the last clearing it. Both presets store `deferredNonRetain`
  without checking or acting on the optimization promise. Retention
  bit 0 governs self, subsequent bits govern references in order.
  Repeated targets keep their multiplicity. Check every use against
  the incoming live set, then apply clears. A later use fails in
  strict mode. Lenient `deadRefs` extends lifetimes and can cost more
  memory. Releases include references of skipped segments. See
  [retention traces](audit/syntax.md#retention-and-lifetimes).
* **7.4.12–15 and Annex F.** Profiles start with global declarations
  when present. A page list must include the global set. Without
  declarations profile 1 applies. The note under Table F.8 limits the
  16-pixel templates in profiles 1 and 2 to four AT pixels.
  `readU32s` reads IDs tail-recursively
  after an extent check. Control discards them without validating order,
  subsets or profile conformance. `Huffman.parseCodeTable` handles
  type 53. Extension bits 29, 30 and 31 indicate standard, dependent
  and necessary respectively. Bit 31 requires bit 29. Unsupported
  necessary extensions fail. Optional unknowns and comment bodies
  (`20000000` ISO 8859-1, `20000002` UCS-2, hex) are skipped.
  See [profiles](audit/profile.md#profiles) and [extensions](audit/profile.md#extensions).

### Page and file policy

* **7.2.6, 7.3.2 and Annex D.** Require page information before
  regions and trailers. Reject duplicate information, use after end
  and declared page count mismatch. Both presets tolerate a first page
  other than 1, early page-local metadata (27 observed files) and a
  nonzero EOF association (`eofPage`, e.g. `042_1.jb2`). Sequential
  EOF is optional. Random access requires EOF, though physical
  exhaustion in the header loop can succeed, as for an empty file
  declaring zero pages. See [graph tests](audit/syntax.md#graph-policy-replays).
* **7.4.7–10 and 8.2.** Output follows page information order even
  when pages finish in reverse. Both presets tolerate missing page
  indications in bits 1 and 5. With bit 6 clear strict checks the
  default operator at placement, leaving unused intermediates unchecked.
  Lenient can use the supplied operator. Refinement of the page itself
  requires REPLACE independently of the default operator. On an
  unknown-height page, a reference within the width uses the default
  pixel even before those rows are allocated.
* **Stripes.** The first end row is measured from zero and subsequent
  distances from the previous end. Reject repeated, decreasing,
  excessive or out-of-bounds markers. Unknown height requires striping
  and a marker and yields last end row plus one. Both presets tolerate
  writes crossing stripe boundaries. See the [page policy tests](audit/page.md#page-policy-and-regressions-86p1).

## 6. PDF embedding (ISO 32000 §7.4.7, the `JBIG2Decode` filter)

[ISO 32000-1 §7.4.7, pp. 31–34 and Table 12](audit/file.md#embedded-order-and-pdf-contract)
covers one-bit image XObjects and excludes inline images. ISO 32000-2
was unavailable (§1.1).

* **Producer contract.** Use Annex D.3 without file header, end of
  page or EOF. Each image contains one page, preferably numbered 1.
  Put all page-zero segments in the separate `/JBIG2Globals` stream in
  `/DecodeParms`, even for a single consumer. Images may share globals.
  Ordinary T.88 rules still govern unknown lengths and striped heights.
* **Reader.** `parseEmbedded` parses the physical buffers separately.
  `ParsedFile.orderEmbedded` stably sorts the combined segments by
  number before validation in both presets, retaining original source
  offsets. Duplicate numbers still fail. Both tolerate end markers,
  globals in main and a sole page numbered 2. Neither accepts nonzero
  pages in globals or switches to standalone parsing on a magic prefix.
  Strict default rejects multiple pages. Lenient `firstPage` chooses
  the lowest-numbered page information segment. Explicit selection
  is available through `.only`.
* **Host.** `Page.checkDims` compares `/Width` and `/Height` (details
  4 and 5). Our decoded black is 1. Default DeviceGray black and default
  stencil paint use 0. `Page.toPdfSamples` inverts visible bits for
  default `[0 1]`, preserves them for `[1 0]` and clears padding.
  This follows reader practice. Section 7.4.7 does not explicitly
  prescribe the inversion. See the [API](api.md).
* **Observed results.** The [160-image replay](audit/file.md#pdf-corpus-results)
  recorded 154 strict successes, two lenient-only successes and four
  refusals. Of 156 decoded dimensions 155 matched. See
  [recorded deviations](deviations-from-spec.md) for `bug_674771`
  and pixel differences.

## 7. Interpreting results and limits

The following decisions matter when reproducing an audit or interpreting
a successful decode. Follow the links for exact fixtures and traces.

* **Framing.** 7.1 requires a writer to zero unused final bits and
  readers to ignore them. Nonzero internal fill tolerance is a separate
  6.1 recovery choice. Only type 38 may use the 7.2.7 unknown-length
  sentinel. Skip the AT bytes before seeking `FF AC` for arithmetic or
  `00 00` for MMR, followed by a four-byte row count no greater than
  declared height. MMR needs 24-bit EOFB (`001001` hex) before that
  delimiter and on every Annex C plane, including the last. Bounded
  generic, pattern and positive-BMSIZE collective bitmaps can omit it.
  Zero BMSIZE means raw rows. See [MMR framing and damaged rows](audit/mmr.md#padding-and-row-policy).
* **Arithmetic.** All 47 Table E.1 entries agree. The [MQ audit](audit/mq.md#findings-and-disposition)
  resolves repeated shifts in E.8 and the 20-bit mask in E.9. Production
  uses E. General equivalence to G remains unproved. Virtual `FF` input
  can complete a short slice. Success alone does not validate termination.
  [Annex A](audit/integer.md) reaches magnitude 4436 + 2³² − 1.
  Negative zero is OOB, permitted for IADS and IADW. A.3 codes IDs. Integer contexts reset between segments.
  Dictionaries can retain generic and refinement bitmap contexts.
  RI is 0 or 1 and CURT is in 0…L−1. See the
  [text caller domains](audit/text.md#caller-domains-and-malformed-recovery-86h2c).
* **Huffman.** Use signed 32-bit values within the selected table
  and field domain. Low-level inversion covers wider values. The
  [184-row comparison](audit/huff.md) interprets B.7 line 5 as
  −64…−33. HTHIGH is one past the normal range. Supply one table per custom
  selector in DH, DW, BMSIZE, AGGINST or FS, DS, DT, RDW, RDH, RDX,
  RDY, RSIZE order. Only DW and DS require an OOB line. Set conditionally
  unused selectors to zero where specified. Missing tables fail, while
  surplus references within graph caps can pass. Both presets tolerate
  inactive fields in `042_11` and `042_22`. See the [dictionary policy](audit/symbol.md#flag-and-at-policy)
  and [legacy refusals](audit/text.md#dictionary-call-sites-and-legacy-data).
* **Dictionaries.** 6.5.8.2 uses an ID and offsets for one instance,
  nested text for aggregation. Empty classes and zero-length export
  runs are possible. 6.5.10 toggles after every run and even zero
  total needs one zero. Negative and overshooting runs are malformed.
  [Structural work limits](audit/symbol.md#resource-policy) allow
  `numNewSyms + 1024` empty classes and `2 * total + 2 + 1024` export
  runs. Exceeding a resource limit can reject a valid stream.
* **Halftones.** A single pattern needs zero index planes and selects
  index zero. The [grid check](audit/pattern.md#independent-figure-check)
  follows the positive HRX contribution to y in the procedure.
* **Proof scope.** [C9](../JBIG2Spec/C9.lean) and
  [C11](../JBIG2Spec/C11.lean) compare Lean implementations,
  including diagnostics at the public boundary. Shared parsing and
  validation still require direct review against the text.
  [C12](../JBIG2Spec/RoundTrip.lean) covers successful one-page
  generic and symbol encodes, sequential or embedded, with strict
  decoding at the same limits. These results do not certify all
  profiles, conformity of accepted inputs or third-party consumers.
