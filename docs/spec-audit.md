# T.88 (08/2018) specification audit

**Review complete for the bilevel decoder at `dbf52eb16550b750eeea0bbeb8114123fa135b92`,
2026-12-16.** Every in-scope procedure has a recorded disposition.
The review found and corrected valid-input failures, including embedded
segment ordering, repeated references and the default pixel in unallocated
page rows. The remaining choices concern interpretation of the text,
malformed streams, explicit resource limits and excluded features.
No known in-scope conforming pixel discrepancy remains from this review.

This is a review of the Lean specification against ITU-T T.88. The
[proofs and their limits](#sign-off) and [comparisons with other readers](deviations-from-spec.md)
answer different questions. Successful decoding does not certify that a
producer obeyed every stream restriction.

## Acquire and identify the source

Run `python3 -I scripts/fetch-t88.py` to acquire the
[ITU package](https://www.itu.int/rec/T-REC-T.88-201808-I/en) or pass a
local ZIP or PDF. The script checks the PDF against the
[independent checksum record](https://github.com/microsoft/jbig2_rs/blob/main/validation/source-provenance.json)
and writes `docs/ITU-T_T_88__08_2018.pdf`. The ITU document retains
its own terms. Keep the local copy out of version control.

The cover, history on p. i and running headers identify edition 2.0,
approved 2018-08-29, also ISO/IEC 14492:2019. The consolidated edition
includes Amendments 1–3. I rechecked the SHA-256 hashes of the ITU
package, PDF, both Annex K archives, T.6 and ISO 32000-1 against the
[verified downloads](standard.md#11-verified-downloads). For layout text
use `pdftotext -layout docs/ITU-T_T_88__08_2018.pdf -`. Page references
below are printed numbers. Add 12 to Arabic page numbers for PDF pages.

## Evidence by procedure

I reconciled the printed contents on pp. iii–iv with the
[clause and module map](standard.md#2-clause--annex--plan-3-stage--module)
and linked reports. They record the initial revisions, page and figure
checks, Lean declarations, examples and subsequent fixes. The revision
above is the final review point for all rows. It includes those corrections.
The map covers all 16 segment syntax sections in 7.4 and all 22 type numbers.
Annexes A–F are normative. Annexes G–K and clauses 9–11 are informative.

| Clause and pages | Decision and evidence |
|---|---|
| 0–3, pp. v–x, 1–3 | Review final decoded pages, including documents with lossy, lossless or progressive data. The introduction permits different internal representations. T.6 supplies MMR. T.45 concerns excluded colour data, ISO 8859-1 and 10646 the [comment bodies](audit/profile.md#extensions) skipped by this reader. |
| 4–5, pp. 3–13 | [Byte and bit readers](../JBIG2/Bytes.lean) use MSB-first packing, big-endian fields, low bit numbered zero and two's complement for signed fields. See `rd_u16`, `rd_u32`, `rd_i32`, `readBits_ok` and [byte tests](../Tests/Bytes.lean). Arrays start at zero. [Bitmap checks](audit/bitmap.md#bitmap-conventions-and-combination) cover all five operators and top-left origin. Section 5.6 Note 1 leaves display polarity to the application. |
| 6.1, p. 13 | Unused parameters can be unspecified. Explicit conditional zero fields remain producer obligations. Decoder behavior outside stream restrictions is undefined. See [both presets](deviations-from-spec.md#5-what-the-two-presets-accept). |
| 6.2–6.3, 7.4.6–7, pp. 14–25, 72–77 | [Generic and refinement](audit/bitmap.md) check all seven template layouts, adaptive pixels, causal windows, prediction, skip and reference selection. [MMR](audit/mmr.md) checks 104 white, 104 black and 18 mode entries against T.6, row transitions and framing. |
| 6.4, 7.4.3, pp. 25–33, 59–69 | [Text](audit/text.md) covers eight placements, strip and instance loops, IDs, signed refinement displacement, bounded size slices and caller ranges. Symbol code lengths use Table 32 despite the prose references to Table 29. |
| 6.5, 7.4.2, pp. 33–40, 55–59 | [Dictionaries](audit/symbol.md) cover direct and collective coding, import order, retained contexts, single refinement, aggregation and exports. The example on p. 36 resolves the column interval. One instance uses 6.5.8.2.2, with no text strip fields. |
| 6.6–6.7, 7.4.4–5, C, pp. 41–46, 69–72, 103–104 | [Patterns and halftones](audit/pattern.md) cover dictionary cuts, fixed-point grid and skip, all planes, Gray conversion and placement. The procedure resolves the sign in Figure 26. One pattern selects index zero without coded planes. |
| 6.2.7, 6.4.12, 6.8, 7.4.16, pp. 20–21, 32–33, 46–47, 81–82 | [Colour boundary](audit/profile.md#colour-boundary) identifies page transparency, colour regions and palettes as unsupported. A file declaration alone has no pixel effect. |
| 7.1–7.3, pp. 47–54 | [Syntax and lifetimes](audit/syntax.md) cover headers, special lengths, numbering, references, page association, deferred non-retain and actual retention bits. Unused final bits must be ignored, distinct from [internal padding recovery](audit/mmr.md#padding-and-row-policy). |
| 7.4.1, 7.4.8–11, 8, pp. 54–55, 77–80, 82–85 | [Page checks](audit/page.md) cover region fields, operators, immediate and auxiliary results, stripes, default pixels, page order and completion. [File endings](audit/file.md#file-layout-and-header) distinguish optional sequential EOF from required random-access EOF. |
| 7.4.12, 7.4.14–15, F, pp. 80–81, 124–126 | [Profiles and extensions](audit/profile.md) review F.1–8, profile IDs, comments and unknown extensions. Necessary unsupported extensions fail. IDs are parsed without enforcing profile conformance. |
| A, pp. 89–92 | [Arithmetic integers](audit/integer.md) check all six branches, negative zero, finite payload bounds, IAID and statistics. See the [text tests](audit/text.md#caller-domains-and-malformed-recovery-86h2c) for invalid RI and CURT recovery. |
| 7.4.13, B, pp. 80, 93–102 | [Huffman review](audit/huff.md) checks code assignment, user tables, selectors and all 184 rows. B.7 line 5 encodes through −33. The reader can recover values outside the signed 32-bit producer domain. |
| D, pp. 105–107 | [File and PDF review](audit/file.md) covers sequential, random-access and embedded streams, file flags, logical precedence across globals and main, dimensions and PDF polarity. PDF claims use ISO 32000-1. ISO 32000-2 was unavailable. |
| E, G, pp. 108–123, 127–128 | [Arithmetic coding](audit/mq.md) checks all 47 states, renormalization, byte transfer, termination, context reset and reuse. Repeated shifts in E.8 and the 20-bit mask in E.9 reconcile diagrams and traces. Production uses E. General E/G equivalence is unproved. |
| H, pp. 129–155 | [H.1](annex-h-audit.md) compares the printed bytes, figures, decoded pages and reference images. [H.2](audit/mq.md#findings-and-disposition) checks 256 decisions under both conventions. The blank input cell at EC 106 accounts for one omitted zero byte. |
| 9–11, I, J, bibliography, pp. 85–88, 156–160, 165 | [Informative guidance](audit/profile.md#informative-material) adds no mandatory encoder design, decomposition or decoder procedure. No patent or legal assessment. |
| K, pp. 161–164 | [Archive inventory](audit/profile.md#annex-k-inventory-and-discrepancies), [TT1](annex-h-audit.md) and [TT2–TT7](annex-k-audit.md) explain the ten results. No bundled software was executed. |

## Review checklist

The correction revisions below identify the changes to inspect when
repeating the review. The [ledger](../progress.md) records the tasks.

- [x] **Syntax, files and pages.** `a1151e5` sorts embedded segments
  before validation. `67f6433` checks repeated targets against incoming
  liveness. `2f3fc05` supplies the page default during refinement before
  growth. See `embedded-order`, `structure`, `graphpolicy` and `page`.
- [x] **Entropy coding and framing.** `62ae24f` and `cbd84db` emit and
  require EOFB before the unknown-length MMR delimiter. `b6730b2`
  requires EOFB on every Annex C plane. `684b12c` corrects the HTHIGH
  fixture. See `mq`, `intcode`, `huffman`, `mmr`, `file`, `halftone` and `padding`.
- [x] **Templates.** `085ccbd` preserves the raw extended flag and uses it
  only for arithmetic template zero. Figure 50 and bytes 0–23 resolve
  the conflicting 32-byte wording in 7.4.6.3. Internal calls use ordinary
  templates. `c6ebac3` and `f7eab9d` enforce the MMR template and skip
  restrictions after parsing. See `segmentdata`, `generic` and `refine`.
- [x] **Symbols, text and halftones.** `2374092`, `a0f4afc` and `ca3150e`
  handle redundant runs, empty classes and the required zero-total run.
  `468afd1` adds conforming selector cases alongside stress tests.
  See `dictionary-limits`, `selectors`, `field-policy` and `generated-halftone`.
  [Both legacy files](deviations-from-spec.md) still fail at the predicted
  offsets under both presets.
- [x] **Profiles, extensions and colour.** `c505750` makes the ID reader
  tail-recursive. `c761527` preserves file colour permission while allowing
  bilevel data. See `control` and `file`. The [amendment decisions](standard.md#3-what-the-2018-edition-added-to-the-022000-text)
  and [retention rules](audit/syntax.md#retention-and-lifetimes) resolve
  the earlier flag questions.
- [x] **Published examples.** With 1 as black and padding excluded,
  H.1 pages 1 and 2 (64×56) match Figure H.1 and page 3 (37×8)
  matches Figure H.5. The PDF and DOCX grids and Lean output each have
  zero differences on every page against the three BMPs. The distinct
  TT1 stream fails. TT2–7 fail in dictionaries, TT8 uses excluded colour,
  TT9 and TT10 match their reconstructions. See `annexh` and `annexk`.
- [x] **Presets and budgets.** [Recorded deviations](deviations-from-spec.md#5-what-the-two-presets-accept)
  distinguish invalid input recovery from resource failures. `6137dd7`
  and `3ed9e31` enforce retained-byte limits in page writers and after
  releases. The `decode` suite includes a page needing 12 bytes strictly
  and 18 with dead references retained. Neither preset guarantees success
  on all valid streams under finite budgets.

## Sign-off

The [full replay at `6667854`](deviations-from-spec.md#6-reproduction-and-results)
passed all 37 suites and both independent Annex scripts. Of 160 PDF
images, 154 decoded strictly, two needed lenient mode and four had
documented refusals. No unexplained PDF differences remained. The
standalone comparison deliberately omits the external reader on one
known nonterminating case and checks Lean's refusal. The changes
through `dbf52eb` add the walk resource proof, its import
and registrations, reports and ledger updates. Decoder, specification
entry points, encoders and test fixtures are unchanged.

I ran the following at `dbf52eb`.

```sh
git diff --stat 6667854 dbf52eb
lake build && lake build tests && lake exe tests && scripts/check-hygiene.sh
```

All 37 default suites passed. The axiom check covered 2,015 theorems.
The closure scan covered 6,177 declarations and reported only `propext`,
`Classical.choice` and `Quot.sound` for both public entry points.

- [C9](../JBIG2Spec/C9.lean) relates each arithmetic and Huffman text
  and dictionary path to its diagnostic and checked specifications.
  The Huffman lemmas assume valid assigned codes for the selected tables.
- [C11](../JBIG2Spec/C11.lean) compares both public implementations at the
  same options and limits, preserving page metadata, visible pixels and
  complete errors. Shared parsers and graph checks require the independent
  review above. C11 does not compare presets or formalize the prose.
- [C12](../JBIG2Spec/RoundTrip.lean) gives strict decoding at the original
  limits after successful generic or symbol page encoding, sequential or
  embedded. It makes no claim about arbitrary external encoders.

This signs off the **T.88 review (8.6a)**. [Logical totality](totality.md),
the separate end-to-end resource proofs and the M8 milestone decision
have their own criteria. This report does not certify profiles, PDF
consumers or a compiled runtime.
