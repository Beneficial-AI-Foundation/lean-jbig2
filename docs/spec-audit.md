# T.88 (08/2018) specification audit

**Audit in progress.** Task 8.0 obtained and verified the 2018 text on 2026-12-16. Task 8.6a checks the Lean specification
against that text before M8. Passing differential tests and proving equivalence between
two Lean programs provide separate evidence.

## Acquire and identify the source

Run `python3 -I scripts/fetch-t88.py` to download the [ITU package](https://www.itu.int/rec/T-REC-T.88-201808-I/en).
The script also accepts a path to the ZIP or PDF. It verifies the PDF against the
[independent checksum record](https://github.com/microsoft/jbig2_rs/blob/main/validation/source-provenance.json)
and writes `docs/ITU-T_T_88__08_2018.pdf`. Record the observed digest, size, title page,
edition and source terms in [standard.md](standard.md). The MIT license covers project
code and documentation. The ITU document retains its own terms.

## Evidence by procedure

- [MMR, T.6 code tables, and block framing](audit/mmr.md)
- [Bitmap composition, generic and refinement templates](audit/bitmap.md)
- [Segment syntax, validation and retention](audit/syntax.md)
- [Page flags, striping and refinement references](audit/page.md)
- [File organizations, embedded streams and PDF globals](audit/file.md)
- [Profiles, extensions, colour and informative annexes](audit/profile.md)
- [Pattern dictionaries, halftones and gray-scale planes](audit/pattern.md)
- [Arithmetic integers and symbol IDs](audit/integer.md)
- [Huffman decoding, custom tables and all 184 standard lines](audit/huff.md)
- [Arithmetic coding, Annexes E and G, and the complete H.2 trace](audit/mq.md)
- [Annex H.1 pages](annex-h-audit.md) and [Annex K streams](annex-k-audit.md)

- [Symbol dictionaries, aggregation and retained contexts](audit/symbol.md)
- [Text placement, refinement and legacy refusals](audit/text.md)

## Review checklist

Use the [clause map](standard.md#2-clause--annex--plan-3-stage--module) as a starting
point. Reconcile it against the official contents, including cross-referenced procedures,
tables, diagrams and amendments. For each applicable requirement record the clause and
page, Lean declaration, checked revision, test or proof, and disposition. Identify
informative material and excluded features explicitly.

- [ ] Check segment syntax, ordering, references, retention, unknown lengths, page
      composition, stripes, all file organizations and embedded globals.
- [ ] Check arithmetic coding, integer and symbol IDs, Huffman tables, MMR and termination.
- [ ] Check bitmap operators, generic and refinement templates, adaptive pixels, typical
      prediction and the extended template.
- [ ] Check symbol dictionaries, aggregation, text placement, patterns and halftones.
      Confirm the single-instance rule and the two recorded legacy refusals.
- [ ] Check profiles, extensions and unsupported colour handling. Resolve the open
      questions in sections 3 and 7 of the clause map.
- [ ] Compare each of the three decoded Annex H.1 pages with the published figures.
      Record dimensions, bit polarity, comparison method and results per page. Check
      the Annex H.2 trace and inventory the Annex K data against the corpus manifest.
- [ ] Review strict and lenient deviations separately. Record implementation defects
      as ledger tasks, add regression tests and recheck affected proofs after fixes.

## Sign-off

Record the audited revision and evidence for every row. Resolve discrepancies or document
agreed deviations, rerun the corpus and axiom checks, and link the final report from
`docs/verification.md`. Keep M8 open while any applicable requirement lacks a disposition.
