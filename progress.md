# lean-jbig2 progress ledger

Maintained by `/next-wave`. The orchestrator is the only writer of this file.
Parallel limit: 4
Usage gate: 95%
Design document: Plan.md

## How to read this file
* Status: `todo` · `doing (date)` · `done (date)` · `blocked (why)` · `split (into …)`.
* Needs: task IDs that must be `done` before this one starts.
* Owns: the files or directories this task may create or modify. Tasks whose Owns
  overlap never run in the same wave unless both are `wt`.
* Par: `new` (creates only new files; shared checkout; single-file checks only) ·
  `wt` (edits existing files; own git worktree; builds and tests there) ·
  `solo` (the orchestrator does it alone).
* Later phases are deliberately coarse; each task is split (size check) when its phase
  becomes current. Proof tasks name their theorem IDs from Plan.md §4 (S1–S6, C1–C12).
* Clause and annex numbers are those of ITU-T T.88 (08/2018); `docs/standard.md` (task 0.5)
  is the place to look when a number here does not match the text.
* "jpeg2000-lean@e8114f5" means the sibling repository
  `Beneficial-AI-Foundation/jpeg2000-lean` at commit
  `e8114f5e64a626a326e06dea78c9dde14070d04a` (its `main` on 2026-12-15). It is private:
  read it with `gh` or from a local checkout next to this one (`../jpeg2000-lean`).

## Current wave
* Wave 3 (2026-12-16): 0.4 (new), 0.7 (new), 0.8 (wt)

## Branches and PRs
| Phase | Branch | Base | PR | State |
|---|---|---|---|---|
| 0 | `phase-0-infra` | `origin/main` | [#1](https://github.com/Beneficial-AI-Foundation/lean-jbig2/pull/1) | draft |
| 1 | `phase-1-segments` | `phase-0-infra` | — | none |
| 2 | `phase-2-arith` | `phase-1-segments` | — | none |
| 3 | `phase-3-generic` | `phase-2-arith` | — | none |
| 4 | `phase-4-refine-huffman` | `phase-3-generic` | — | none |
| 5 | `phase-5-symbols-text` | `phase-4-refine-huffman` | — | none |
| 6 | `phase-6-halftone` | `phase-5-symbols-text` | — | none |
| 7 | `phase-7-api` | `phase-6-halftone` | — | none |
| 8 | `phase-8-equivalence` | `phase-7-api` | — | none |
| 9 | `phase-9-safe-pdf` | `phase-8-equivalence` | — | none |
| 10 | `phase-10-speed` | `phase-9-safe-pdf` | — | none |
| 11 | `phase-11-hardening` | `phase-10-speed` | — | none |
States: none · draft · awaiting-ci · ready (<date>) · changes-requested · merged · closed.

## Phase 0 — Infrastructure
Plan.md §7 row 0, §3 ground rules, §8, §12, §13 "First steps". Exit: **M0**: CI green; `scripts/fetch-corpus.py --check` verifies every file; jbig2dec baseline numbers recorded.
| ID | Task | Needs | Owns | Par | Status |
|---|---|---|---|---|---|
| 0.1 | Lake skeleton adapted from jpeg2000-lean@e8114f5: `lean-toolchain` (v4.36.0), `lakefile.lean` (package `jbig2`; default-target libs `JBIG2`, `JBIG2Spec`, `JBIG2Encode`; lib `Tests` by glob, exe `tests`, libs `Bench` and `Fuzz` all inside `meta if get_config? libraryOnly != some "true"`; `autoImplicit = false`, `relaxedAutoImplicit = false`), umbrellas `JBIG2.lean`/`JBIG2Spec.lean`/`JBIG2Encode.lean`, `Tests/Main.lean` runner (suite list, nonzero exit on failure), `.gitignore` (`.lake/`, `corpus/files`, `.claude/worktrees/`, `__pycache__/`), `CLAUDE.md` (commands, the gate, concurrent-build rule, Lean MCP rule, shared registries, layout, conventions incl. Plan §3 rules 5 and 6, attribution — every item of the skill's Appendix B), `.mcp.json` (`lean-lsp-mcp==0.33.0`, `lean_build` disabled), a README stub | — | `lean-toolchain`, `lakefile.lean`, `JBIG2.lean`, `JBIG2Spec.lean`, `JBIG2Encode.lean`, `Tests/Main.lean`, `.gitignore`, `CLAUDE.md`, `.mcp.json`, `README.md` | solo | done (2026-12-16) |
| 0.2 | `Limits` (page side and area, pages, segments, referred-to segments per segment, symbols per dictionary and in total, symbol side, text-region instances, patterns, halftone grid cells, Huffman table lines, retained bitmap bytes, decoded bytes, per-stage work) with documented defaults and a `check` that returns `Error.limitExceeded`; `Error` as data (kind: `truncated`, `malformed`, `unsupported`, `limitExceeded`; a stage; an offset; at most a few numbers; no formatted text — Plan §3 rule 6) + a unit suite | 0.1 | `JBIG2/Limits.lean`, `JBIG2/Error.lean`, `Tests/Basic.lean` | new | done (2026-12-16) |
| 0.3 | Hygiene guard adapted from jpeg2000-lean@e8114f5 (`scripts/hygiene.py`, `scripts/check-hygiene.sh`): forbidden constructs in `JBIG2/`, `JBIG2Spec/`, `JBIG2Encode/` (Plan §3 rule 1), `sorry`, `axiom` and `native_decide` anywhere; every non-private theorem of `JBIG2/` and `JBIG2Spec/` listed in `scripts/axioms.lean`; `#print axioms` check; `--self-test` | 0.1 | `scripts/check-hygiene.sh`, `scripts/hygiene.py`, `scripts/axioms.lean` | new | done (2026-12-16) |
| 0.4 | CI on Linux + macOS adapted from jpeg2000-lean@e8114f5: pinned actions and elan, build, tests, hygiene guard and its self-test, Python lint; corpus fetch + verify as a cached step before the tests | 0.1 | `.github/workflows/ci.yml` | new | doing (2026-12-16) |
| 0.5 | `docs/standard.md`: which text of T.88 the specification follows and where it was obtained (08/2018 if its PDF can be fetched, else 02/2000 + Amendment 2 — Plan §10 open question; the text itself is never committed); a map clause/annex → Plan §3 stage → module; what the 2018 edition added (Amd 2 extended template: in scope; Amd 3 colour, clause 6.8, palette segments: rejected as `unsupported`; new flag bits in the file and segment headers), each with its clause; Annex H.1 and H.2; the PDF rules of ISO 32000 §7.4.7 paraphrased (read 32000-2 if obtainable; the wave-0 survey read 32000-1) | — | `docs/standard.md` | new | done (2026-12-16) |
| 0.6 | Corpus: `corpus/manifest.json` with one group per source of Plan §8.2 (`annex-h.jbig2` from jbig2dec; the 27 `042_*`/`amb_*` streams, base bitmaps and zips of `ArtifexSoftware/tests` `jbig2/`; jbig2dec's decoded-page checksums from `test_jbig2dec.py`; the T.88 Annex K attachment, its contents listed; SerenityOS `Tests/LibGfx/test-inputs/jbig2`; hayro-jbig2 `tests/`), a benchmark set per Plan §8.6, each file with source URL, pinned commit, SHA-256, licence, role; `scripts/fetch-corpus.py` adapted from jpeg2000-lean@e8114f5 (stdlib only, verifies every hash, `--check`); `docs/corpus.md` (sources, licences, what is committed and what is fetch-only; a source that cannot be fetched or whose licence forbids use is recorded, not silently dropped) | — | `corpus/manifest.json`, `scripts/fetch-corpus.py`, `docs/corpus.md` | new | done (2026-12-16) |
| 0.7 | Oracles and baseline: `scripts/decode-ref.py` (runs `jbig2dec` on a file, or with `-e` on an embedded stream and its globals, to PBM; runs a second decoder of independent lineage when installed — poppler `pdfimages` for PDFs, hayro-jbig2, or PDFium through pdf.js; skips cleanly when a tool is missing; records tool versions), `scripts/bench-jbig2dec.sh` (median of N runs over the benchmark set, machine info), first numbers in `docs/performance.md` as the Plan §6 target; the choice of second oracle recorded (Plan §10 open question) | 0.6 | `scripts/decode-ref.py`, `scripts/bench-jbig2dec.sh`, `docs/performance.md` | new | doing (2026-12-16) |
| 0.8 | PDF corpus: `scripts/extract-pdf-jbig2.py` (stdlib + `qpdf` when present; for every `/JBIG2Decode` image writes the embedded stream after preceding filters, its `/JBIG2Globals` stream, and the dictionary's width, height, `/Decode`, `/ImageMask`), a `pdf_jbig2` group in the manifest from public PDFs pinned by commit (pdf.js `test/pdfs`, PDFBox, `ArtifexSoftware/tests`, pdfium_tests `third_party/jbig2`, scanned public documents; source PDFs as role `pdf-source`), `docs/corpus.md` section | 0.6 | `scripts/extract-pdf-jbig2.py`, `corpus/manifest.json`, `docs/corpus.md` | wt | doing (2026-12-16) |
| 0.9 | M0 check: CI green on the PR, `fetch-corpus.py --check` passes, baselines in `docs/performance.md` | 0.1–0.8 | — | solo | todo |
Exit criterion checked: [ ]

## Phase 1 — Containers and segments
Plan.md §7 row 1, §3, §5.2 "Segments and pages"; T.88 7.2–7.4, Annex D. Exit: **M1**: every corpus stream parses to a segment list identical to an independent walker's; parse ∘ serialise round trip proved for segment headers and the fixed-layout data headers.
| ID | Task | Needs | Owns | Par | Status |
|---|---|---|---|---|---|
| 1.1 | Byte reader (big-endian `u8`/`u16`/`u32`, signed 32-bit, sub-ranges, bounds proved, progress lemmas) and an MSB-first bit reader for Huffman and MMR data (peek, skip, byte alignment), generic enough that decoders can be stated over a bit list (Plan §5.1) | 0.2 | `JBIG2/Bytes.lean`, `Tests/Bytes.lean` | new | todo |
| 1.2 | Segment header parser (7.2): segment number, flags, type (7.3 as an enumeration with reserved values kept), referred-to count in short and long form with retention bits, referred-to numbers of 1, 2 or 4 bytes by segment number, page association of 1 or 4 bytes, data length incl. the unknown-length value | 1.1 | `JBIG2/Segment.lean`, `Tests/Segment.lean` | new | todo |
| 1.3 | Organisations (Annex D): file header (D.4: ID string, flags incl. the 2018 bits for extended templates and colour, page count), sequential and random-access layout, embedded organisation with an optional globals stream placed first; the end of an unknown-length immediate generic region (7.2.7); result: segments with header and a data byte range | 1.2 | `JBIG2/File.lean`, `Tests/File.lean` | new | todo |
| 1.4 | Region segment information field (7.4.1), page information (7.4.8), end of stripe (7.4.10), end of page and end of file, profiles (7.4.12, parsed and kept), extension (7.4.14: skipped unless marked necessary, then `unsupported`) as typed records | 1.1 | `JBIG2/Region.lean`, `JBIG2/PageInfo.lean`, `Tests/Region.lean` | new | todo |
| 1.5 | Data headers of the coded segment types as typed records, strict on reserved bits: symbol dictionary (7.4.2 flags, adaptive-template bytes, counts), text region (7.4.3 flags, Huffman flags, refinement template bytes, instance count; the colour flag → `unsupported`), pattern dictionary (7.4.4), halftone region (7.4.5), generic region (7.4.6, incl. the extended-template flag and its twelve adaptive pixels), generic refinement region (7.4.7), code table header (Annex B.2); colour palette segments → `unsupported` | 1.4 | `JBIG2/SegmentData.lean`, `Tests/SegmentData.lean` | new | todo |
| 1.6 | Structure validation, once, before any decoding: every referred-to number is smaller and exists; referred types allowed for the referring type (7.3 and each 7.4.x); page association rules; segment, reference and declared-size counts against `Limits`; result a `Structure` whose references are indices with proofs, so the control procedure terminates structurally | 1.3, 1.5 | `JBIG2/Structure.lean`, `Tests/Structure.lean` | new | todo |
| 1.7 | Serialisers (segment header, region information, page information, file header, the 1.5 data headers) and the round-trip theorems `parse (serialise x) = x` for well-formed records | 1.2, 1.5 | `JBIG2Encode/Segment.lean`, `JBIG2Spec/SegmentRoundTrip.lean` | new | todo |
| 1.8 | Segment dump exe (`lake exe segment-dump <file> [globals]`), an independent Python walker (`scripts/walk-segments.py`, stdlib only, written from T.88 without reading the Lean parser) and `scripts/diff-segments.py` comparing the two on every corpus stream; the walker also prints the set of segment types per stream, which later phases use to pick their differential set | 1.6, 0.6 | `Tests/SegmentDump.lean`, `scripts/walk-segments.py`, `scripts/diff-segments.py` | new | todo |
| 1.9 | M1 check | 1.1–1.8 | — | solo | todo |
Exit criterion checked: [ ]

## Phase 2 — Arithmetic and integer coding
Plan.md §7 row 2, §5.2 "Arithmetic coder and integers", §10 "The MQ coder is ported"; T.88 Annex E, G, A. Exit: **M2**: C1, C2 and C3 proved; the arithmetic test sequence of Annex H.2 decodes; 10⁶ random round trips; decoder throughput measured.
| ID | Task | Needs | Owns | Par | Status |
|---|---|---|---|---|---|
| 2.1 | `JBIG2Spec.MQ`: port of jpeg2000-lean@e8114f5 `Spec/MQ.lean` (Qe table, `INITDEC`/`DECODE`/`RENORMD`/`BYTEIN` over `Nat`/`List UInt8`), re-read line by line against T.88 Annex E and G; contexts indexed by any `Nat` below a given count (no fixed 19); the Annex H.2 test sequence as a `#guard`; record in the module doc what differs from T.800 Annex C, if anything | 0.2 | `JBIG2Spec/MQ.lean` | new | todo |
| 2.2 | Reference MQ encoder: port of `Encode/MQ.lean` with the T.88 flush and end marker | 2.1 | `JBIG2Encode/MQ.lean` | new | todo |
| 2.3 | Fast MQ decoder: port of `JPEG2000/MQ.lean` in its post-speed-phase form (`Dec.step`, packed 256-entry table indexed by the context byte, context bytes in a `ByteArray` of any size up to 2¹⁶ and beyond, no GMP, bounded reads); no Tier-1 specifics | 2.1 | `JBIG2/MQ.lean` | new | todo |
| 2.4 | C1: port of `Spec/MQRoundTrip.lean` — `mqDecode (mqEncode s) = s` | 2.1, 2.2 | `JBIG2Spec/MQRoundTrip.lean` | new | todo |
| 2.5 | C2: port of `Spec/MQEquiv.lean` and `Spec/MQTable.lean` — fast decoder = `JBIG2Spec.MQ` on every input, any context count | 2.3 | `JBIG2Spec/MQEquiv.lean`, `JBIG2Spec/MQTable.lean` | new | todo |
| 2.6 | Integer coding, spec and encoder (Annex A): the `IAx` procedure with its 9-bit running context and range tree, out-of-band, the value bounds; `IAID` at a given code length; the mirror encoders | 2.1, 2.2 | `JBIG2Spec/IntCode.lean`, `JBIG2Encode/IntCode.lean` | new | todo |
| 2.7 | Fast integer and symbol-ID decoders on the fast MQ decoder; results in fixed width with the bound proved | 2.3, 2.6 | `JBIG2/IntDecode.lean` | new | todo |
| 2.8 | C3: integer and symbol-ID decoding inverts the encoders (on top of C1); fast = spec (on top of C2) | 2.4, 2.5, 2.7 | `JBIG2Spec/IntCodeRoundTrip.lean`, `JBIG2Spec/IntCodeEquiv.lean` | new | todo |
| 2.9 | Tests (Annex H.2 test sequence; 10⁶ random round trips behind an environment variable with a small default; fast vs spec in lockstep; integers at every range boundary and out-of-band) and a throughput benchmark | 2.2, 2.3, 2.7 | `Tests/MQ.lean`, `Tests/IntCode.lean`, `Bench/MQ.lean` | new | todo |
| 2.10 | M2 check | 2.1–2.9 | — | solo | todo |
Exit criterion checked: [ ]

## Phase 3 — Bitmaps, pages and generic regions
Plan.md §7 row 3, §5.2 "Generic regions", "MMR", §6; T.88 6.2, 7.4.6, 7.4.8, clause 8. Exit: **M3**: C5, C6 and C7 proved; every corpus stream that uses only generic regions decodes to pages bit-identical to jbig2dec.
| ID | Task | Needs | Owns | Par | Status |
|---|---|---|---|---|---|
| 3.1 | Bitmaps: packed `Bitmap` (width, height, row stride, `ByteArray` with a size proof; allocation checked against `Limits`; `get` reading 0 outside; `set` with proof), the spec bitmap (pixel by pixel) and the abstraction function between them; the five combination operators per pixel (8.2) | 0.2 | `JBIG2/Bitmap.lean`, `JBIG2Spec/Bitmap.lean`, `Tests/Bitmap.lean` | new | todo |
| 3.2 | Word-level combination of a source bitmap into a destination at any signed offset, clipped; C5: equals the per-pixel definition and changes nothing outside the destination | 3.1 | `JBIG2/Combine.lean`, `JBIG2Spec/CombineEquiv.lean`, `Tests/Combine.lean` | new | todo |
| 3.3 | Spec generic region decoder (6.2.5): the four templates as offset lists (the figures of 6.2.5.3), the four adaptive pixels or the twelve of the extended template, with their admissible window, the context for each pixel, typical prediction (6.2.5.7), the skip mask | 3.1, 2.1 | `JBIG2Spec/Generic.lean` | new | todo |
| 3.4 | Fast generic region decoder: context register slid from the rows above, a fast path for the nominal adaptive positions and a general path (which also serves the extended template), typical prediction as a row copy; tests fast = spec on random data bytes (any bytes decode to some bitmap) | 3.3, 2.3 | `JBIG2/Generic.lean`, `Tests/Generic.lean` | new | todo |
| 3.5 | Reference generic region encoder (mirror of 3.3) and the round trip `decode (encode b) = b` (C6, second half) | 3.3, 2.2, 2.4 | `JBIG2Encode/Generic.lean`, `JBIG2Spec/GenericRoundTrip.lean` | new | todo |
| 3.6 | C6, first half: fast = spec pixel by pixel for all four templates, every admissible adaptive position, typical prediction and skip, by the context-register invariant | 3.4, 2.5 | `JBIG2Spec/GenericEquiv.lean`, `JBIG2Spec/GenericEquiv/` | new | todo |
| 3.7 | MMR spec and encoder (6.2.6, T.6): mode codes and run-length code tables as data, the bit-by-bit decoder with JBIG2's rules (fixed row count, no end-of-line codes, optional end-of-block, byte alignment after), the mirror encoder | 3.1, 1.1 | `JBIG2Spec/Mmr.lean`, `JBIG2Encode/Mmr.lean` | new | todo |
| 3.8 | Fast MMR decoder (lookup tables; safe-pdf's `SafePdf/Quarantine/CCITT.lean` is the starting point) and C7: fast = spec, decode inverts encode | 3.7 | `JBIG2/Mmr.lean`, `JBIG2Spec/MmrEquiv.lean`, `Tests/Mmr.lean` | new | todo |
| 3.9 | Generic region segments (7.4.6: header + data → region bitmap, incl. the row count of an unknown-length region) and page make-up (clause 8): page bitmap from page information under `Limits`, default pixel value, the combination-operator override rule, stripes and pages of unknown height, placing an immediate region with 3.2 | 3.2, 3.4, 3.8, 1.5, 1.6 | `JBIG2/GenericSegment.lean`, `JBIG2/Page.lean`, `Tests/Page.lean` | new | todo |
| 3.10 | First `JBIG2.decodeFile` (the control procedure of 7.1 over the validated `Structure`: page information, immediate generic regions, end of stripe, page and file; other coded types return `unsupported` until their phase), exe `page-dump` (one PBM per page), `scripts/diff-pages.py` (against `scripts/decode-ref.py`, restricted to the streams whose segment types are supported, using 1.8's type sets) | 3.9, 1.8, 0.7 | `JBIG2/Decode.lean`, `Tests/PageDump.lean`, `Tests/Decode.lean`, `scripts/diff-pages.py` | new | todo |
| 3.11 | M3 check | 3.1–3.10 | — | solo | todo |
Exit criterion checked: [ ]

## Phase 4 — Refinement and Huffman
Plan.md §7 row 4, §5.2; T.88 6.3, 7.4.7, Annex B. Exit: **M4**: C4 and C8 proved; every corpus stream within the segment types supported so far is bit-identical to jbig2dec; random refinement and Huffman streams from the reference encoder decode identically in spec and implementation.
| ID | Task | Needs | Owns | Par | Status |
|---|---|---|---|---|---|
| 4.1 | Spec generic refinement region decoder (6.3): both templates (the figures of 6.3.5.3) over the region and the reference bitmap at its offset, adaptive pixels of template 0, typical prediction (6.3.5.6) | 3.1, 2.1 | `JBIG2Spec/Refine.lean` | new | todo |
| 4.2 | Fast refinement decoder; tests fast = spec on random data bytes and random reference bitmaps | 4.1, 2.3 | `JBIG2/Refine.lean`, `Tests/Refine.lean` | new | todo |
| 4.3 | Reference refinement encoder and the round trip (C8, second half) | 4.1, 2.2, 2.4 | `JBIG2Encode/Refine.lean`, `JBIG2Spec/RefineRoundTrip.lean` | new | todo |
| 4.4 | C8, first half: fast = spec for both templates, with and without typical prediction | 4.2, 2.5 | `JBIG2Spec/RefineEquiv.lean` | new | todo |
| 4.5 | Huffman spec (Annex B): the table model (lines with prefix length, range length, range low; lower and upper range lines; out-of-band), the code assignment of B.3, bit-by-bit decoding (B.4), the fifteen standard tables as data (B.5); theorems: each standard table is a prefix code, B.3 yields a prefix code or rejects | 1.1 | `JBIG2Spec/Huffman.lean`, `JBIG2Spec/HuffmanTables.lean` | new | todo |
| 4.6 | Fast Huffman decoder (lookup table with a proof field), user table segments (code table data per B.2 under `Limits`), the mirror encoder, and C4: fast = spec, decode inverts encode | 4.5 | `JBIG2/Huffman.lean`, `JBIG2Encode/Huffman.lean`, `JBIG2Spec/HuffmanEquiv.lean`, `Tests/Huffman.lean` | new | todo |
| 4.7 | Segment wiring: generic refinement region segments (7.4.7: refine a referred intermediate region, or the page area when no region is referred), intermediate generic regions, code table segments, the store of intermediate regions with retention, in the control procedure | 4.2, 4.6, 3.10 | `JBIG2/RefineSegment.lean`, `JBIG2/Decode.lean`, `JBIG2/Page.lean`, `Tests/Decode.lean` | wt | todo |
| 4.8 | Generated streams: a file writer for the reference encoder (segments + sequential file, on 1.7) and a suite that writes random refinement and Huffman-table streams, decodes them with spec and implementation, and through `scripts/diff-generated.py` with jbig2dec when installed | 4.3, 4.6, 4.7, 1.7 | `JBIG2Encode/File.lean`, `Tests/Generated.lean`, `scripts/diff-generated.py` | new | todo |
| 4.9 | M4 check | 4.1–4.8 | — | solo | todo |
Exit criterion checked: [ ]

## Phase 5 — Symbols and text
Plan.md §7 row 5, §5.2 "Symbol dictionaries and text regions"; T.88 6.4, 6.5, 7.4.2, 7.4.3. Exit: **M5**: C9 proved for the arithmetic path without refinement, the rest tested against the spec; every corpus stream without halftones is bit-identical to jbig2dec.
| ID | Task | Needs | Owns | Par | Status |
|---|---|---|---|---|---|
| 5.1 | Spec text region decoder (6.4) in `Int`: strips, the delta T / first S / delta S / instance T values, symbol IDs by `IAID` or Huffman, the refinement flag and refined instances (6.4.11), placement for the four reference corners with and without transposition, the instance combination operator, default pixel | 3.1, 4.1, 4.5, 2.6 | `JBIG2Spec/Text.lean` | new | todo |
| 5.2 | Spec symbol dictionary decoder (6.5): height classes, delta height and width, direct-coded symbols, refinement and aggregate symbols (6.5.8.2, by a nested 5.1 decode; the single-instance case), Huffman collective bitmaps (6.5.9: uncompressed or MMR), export flags (6.5.10), input symbols, retained contexts | 5.1, 3.3, 3.7 | `JBIG2Spec/SymbolDict.lean` | new | todo |
| 5.3 | Fast text region decoder: the control flow of 5.1 over the fast components; every coordinate computed without wrap under a bound from `Limits`; tests fast = spec on random data | 5.1, 3.2, 4.2, 4.6, 2.7 | `JBIG2/Text.lean`, `Tests/Text.lean` | new | todo |
| 5.4 | Fast symbol dictionary decoder: symbols shared by reference, no copies on import or export; tests fast = spec on random data | 5.2, 5.3, 3.4, 3.8 | `JBIG2/SymbolDict.lean`, `Tests/SymbolDict.lean` | new | todo |
| 5.5 | Reference encoders for symbol dictionaries and text regions: arithmetic and Huffman, with refinement and aggregation variants, every corner, transposition and operator | 5.2, 3.5, 4.3, 4.6 | `JBIG2Encode/Text.lean`, `JBIG2Encode/SymbolDict.lean` | new | todo |
| 5.6 | Segment wiring: the variable parts of 7.4.2 and 7.4.3 (Huffman table selection incl. referred user tables in order, the symbol-ID code-length table of 7.4.3.1.7), symbol counts summed over referred dictionaries in `Nat` and checked against `Limits`, the symbol code length, context retention between dictionaries; symbol dictionary and text region segments in the control procedure | 5.3, 5.4, 4.7 | `JBIG2/SymbolSegment.lean`, `JBIG2/TextSegment.lean`, `JBIG2/Decode.lean`, `Tests/Decode.lean` | wt | todo |
| 5.7 | C9 for text regions, arithmetic without refinement: fast = spec on every input, errors included | 5.3, 2.8, 3.2 | `JBIG2Spec/TextEquiv.lean` | new | todo |
| 5.8 | C9 for symbol dictionaries, arithmetic without refinement or aggregation | 5.4, 3.6, 2.8 | `JBIG2Spec/SymbolDictEquiv.lean` | new | todo |
| 5.9 | Generated streams: reference-encoder files covering every mode of 5.5, decoded by spec, implementation and jbig2dec; `scripts/gen-jbig2enc.py` producing generic, symbol and refinement streams from rendered pages when `jbig2` (jbig2enc) is installed, added to the differential set | 5.5, 5.6, 4.8 | `Tests/GeneratedText.lean`, `scripts/gen-jbig2enc.py` | new | todo |
| 5.10 | M5 check | 5.1–5.9 | — | solo | todo |
Exit criterion checked: [ ]

## Phase 6 — Halftones
Plan.md §7 row 6, §5.2 "Halftones"; T.88 6.6, 6.7, 7.4.4, 7.4.5, Annex C. Exit: **M6**: C10 proved; every conformance stream and the Annex H.1 example decode bit-identically to jbig2dec and to the published reference bitmaps and checksums.
| ID | Task | Needs | Owns | Par | Status |
|---|---|---|---|---|---|
| 6.1 | Specs: pattern dictionary (6.7: one generic bitmap cut into patterns), grey-scale image decoding (Annex C: Gray-coded bit planes by generic regions, arithmetic or MMR), halftone region (6.6: the grid in 8.8 fixed point, the skip mask of 6.6.5.1, pattern placement with its operator) | 3.3, 3.7 | `JBIG2Spec/PatternDict.lean`, `JBIG2Spec/GrayScale.lean`, `JBIG2Spec/Halftone.lean` | new | todo |
| 6.2 | Fast pattern dictionary and halftone region decoders; the grid's work and the grey-scale planes bounded by `Limits` before allocation; tests fast = spec on random data | 6.1, 3.2, 3.4, 3.8 | `JBIG2/PatternDict.lean`, `JBIG2/Halftone.lean`, `Tests/Halftone.lean` | new | todo |
| 6.3 | Reference encoders for pattern dictionaries and halftone regions | 6.1, 3.5 | `JBIG2Encode/Halftone.lean` | new | todo |
| 6.4 | C10: fast = spec for the three procedures | 6.2, 3.6 | `JBIG2Spec/HalftoneEquiv.lean` | new | todo |
| 6.5 | Segment wiring: pattern dictionary and halftone region segments in the control procedure | 6.2, 5.6 | `JBIG2/HalftoneSegment.lean`, `JBIG2/Decode.lean`, `Tests/Decode.lean` | wt | todo |
| 6.6 | The Annex H.1 example as a suite: every page against jbig2dec's output and the reference images published with the stream; every conformance group of 0.6 against its reference bitmaps or checksums; generated halftone files (6.3) through spec, implementation and jbig2dec | 6.3, 6.5, 4.8 | `Tests/AnnexH.lean`, `Tests/GeneratedHalftone.lean` | new | todo |
| 6.7 | M6 check | 6.1–6.6 | — | solo | todo |
Exit criterion checked: [ ]

## Phase 7 — Embedded streams and the public API
Plan.md §7 row 7, §1 "What we build", §9; T.88 7.1, clause 8, Annex D; ISO 32000 §7.4.7. Exit: **M7**: every stream of the PDF-extracted corpus decodes through `decodeEmbedded` bit-identically to jbig2dec and to a decoder of independent lineage, or its deviation is recorded and agreed.
| ID | Task | Needs | Owns | Par | Status |
|---|---|---|---|---|---|
| 7.1 | Consumer API: `JBIG2.decodeEmbedded : Limits → Option ByteArray → ByteArray → Except Error Page`, `Page` (dimensions, packed rows, resolution), the PDF sample-convention helper, `Options` (strict or lenient, page selection); `docs/api.md` | 6.5 | `JBIG2/Image.lean`, `JBIG2/Decode.lean`, `docs/api.md`, `Tests/Api.lean` | wt | todo |
| 7.2 | Control procedure, complete: random-access files, multi-page files, global segments used by several pages, retention flags releasing dictionaries and intermediate regions (so retained memory is bounded), end of stripe with unknown page height, profile and extension segments | 7.1 | `JBIG2/Decode.lean`, `JBIG2/Page.lean`, `Tests/Control.lean` | wt | todo |
| 7.3 | PDF corpus differential: `scripts/diff-pdf-streams.py` (every `pdf_jbig2` stream with its globals through `page-dump`, jbig2dec and the second oracle; dimensions against the image dictionary) and a suite over the fetched corpus | 7.1, 0.8 | `scripts/diff-pdf-streams.py`, `Tests/Pdf.lean` | new | todo |
| 7.4 | Deviations: every disagreement or rejected real stream from 7.3 triaged (our defect → a fix task in the phase it belongs to; a producer's deviation → tolerated or rejected, as jbig2dec and the second oracle do or do not), each recorded in `docs/deviations-from-spec.md` and in Decisions | 7.2, 7.3 | `docs/deviations-from-spec.md` | solo | todo |
| 7.5 | M7 check | 7.1–7.4 | — | solo | todo |
Exit criterion checked: [ ]

## Phase 8 — Equivalence end to end
Plan.md §7 row 8, §4, §5.1, §5.3. Exit: **M8**: C9 (all paths), C11, C12, S2 and S3 proved; `#print axioms` clean.
| ID | Task | Needs | Owns | Par | Status |
|---|---|---|---|---|---|
| 8.1 | `JBIG2Spec.decode`: the spec control procedure and page make-up composed from the stage specs; stage-parameterised skeletons of `decodeFile` and `decodeEmbedded` equal to the real functions by `rfl`; C11 from explicit stage hypotheses | 7.2 | `JBIG2Spec/Decode.lean`, `JBIG2Spec/Equiv.lean` | new | todo |
| 8.2 | C9 completed: the refinement, aggregation and Huffman paths of text regions and symbol dictionaries | 5.7, 5.8, 4.4, 4.6, 3.8 | `JBIG2Spec/TextEquiv/`, `JBIG2Spec/SymbolDictEquiv/` | new | todo |
| 8.3 | C11 with no hypotheses: the segment-data, structure and page make-up equivalences; 8.1's stage hypotheses discharged from C2–C10 | 8.1, 8.2, 6.4 | `JBIG2Spec/C11.lean`, `JBIG2Spec/C11/` | new | todo |
| 8.4 | Reference encoder end to end: a page as one generic region; a page as a symbol dictionary and a text region; sequential file and embedded output | 5.5, 4.8 | `JBIG2Encode/Encode.lean`, `Tests/Encode.lean` | new | todo |
| 8.5 | C12: `decode (encode page) = page` for both encoders of 8.4 | 8.3, 8.4 | `JBIG2Spec/RoundTrip.lean` | new | todo |
| 8.6 | S2 (totality: `#print axioms` on the public entry points, the hygiene guard, a closure audit) and S3 (allocation and work bounded by functions of `Limits` and the input length, per stage and composed; `limitExceeded` when a declared size is over) | 8.1 | `JBIG2Spec/Resources.lean`, `docs/resources.md`, `scripts/closure.lean` | new | todo |
| 8.7 | `docs/verification.md` (what is proved, what is tested, what is assumed, in plain words) and the README section pointing to it | 8.5, 8.6 | `docs/verification.md`, `README.md` | wt | todo |
| 8.8 | M8 check (axioms) | 8.1–8.7 | — | solo | todo |
Exit criterion checked: [ ]

## Phase 9 — safe-pdf integration
Plan.md §7 row 9, §9. Exit: **M9**: safe-pdf renders every JBIG2 image of its corpus, matches MuPDF/pdf.js within the image tolerance, no placeholder boxes for JBIG2.
| ID | Task | Needs | Owns | Par | Status |
|---|---|---|---|---|---|
| 9.1 | Packaging for consumers: a scratch consumer package that requires this repository at a pinned revision with `libraryOnly=true`, builds, and calls the public API; the tested pin recorded; `docs/api.md` final | 7.1, 8.8 | `README.md`, `docs/api.md`, `lakefile.lean` | solo | todo |
| 9.2 | safe-pdf side (separate repo, its own PR): the Lake dependency pinned by full revision with a Decisions entry there; the pure `Quarantine.JBIG2` adapter (`/JBIG2Globals` from `/DecodeParms`, dimensions checked against the image dictionary, sample convention, budgets and typed errors) with tests | 9.1 | (safe-pdf) Lake files, `SafePdf/Quarantine/JBIG2.lean`, adapter tests | wt | todo |
| 9.3 | safe-pdf side: wire image XObjects, stencil masks and mask streams into the confined render path next to the CCITT route; tests per Plan §9 check 3 | 9.2 | (safe-pdf) raster image code and integration tests | wt | todo |
| 9.4 | safe-pdf side: a source-PDF gate from pinned JBIG2-bearing PDFs — every placement against the page reference at a fixed view and tolerance, reference versions recorded | 9.3, 0.8 | (safe-pdf) corpus and worker render comparisons | wt | todo |
| 9.5 | M9 check: consumer tests and worker comparisons run, every JBIG2 occurrence checked, the result recorded in both ledgers | 9.4 | — | solo | todo |
Exit criterion checked: [ ]

## Phase 10 — Speed
Plan.md §7 row 10, §6. Exit: **M10**: the §6 target met on the benchmark set, with numbers in the ledger.
| ID | Task | Needs | Owns | Par | Status |
|---|---|---|---|---|---|
| 10.1 | Benchmark harness: exe `bench` over the benchmark set with a per-stage split, `scripts/bench.sh` against the 0.7 baselines, first numbers in `docs/performance.md` | 7.1, 0.7 | `Bench/Decode.lean`, `scripts/bench.sh`, `docs/performance.md` | wt | todo |
| 10.2 | Profile and optimise (split per hot stage when current); every changed fast function keeps its equivalence theorem | 10.1 | — | wt | todo |
| 10.3 | Parallel page decoding with pure `Task`s, equal to the sequential decoder by theorem | 10.1 | `JBIG2/Parallel.lean`, `JBIG2Spec/ParallelEquiv.lean` | new | todo |
| 10.4 | M10 check | 10.1–10.3 | — | solo | todo |
Exit criterion checked: [ ]

## Phase 11 — Hardening
Plan.md §7 row 11, §8.8–8.9. Exit: **M11**: no crash or limit escape in N CPU-hours of fuzzing; every CVE-class stream rejected or bounded.
| ID | Task | Needs | Owns | Par | Status |
|---|---|---|---|---|---|
| 11.1 | Fuzz harness: mutation of corpus, conformance and reference-encoder streams with tight and default `Limits`; each case reproducible from (seed, index); disagreement with the spec decoder and, optionally, jbig2dec reported | 7.1 | `Fuzz/`, `scripts/fuzz.sh` | new | todo |
| 11.2 | One crafted stream per bug class of Plan §8.9, built with the reference encoder's writers, each rejected or decoded within limits | 7.1, 8.4 | `Tests/Adversarial.lean`, `Tests/adversarial/` | new | todo |
| 11.3 | Lenient mode and its conservativity theorem (lenient = strict on every stream strict accepts) | 8.3 | `JBIG2/Lenient.lean`, `JBIG2Spec/Lenient.lean` | new | todo |
| 11.4 | Independent kernel re-check (lean4lean pinned by commit as a CI tool, as safe-pdf) | 8.8 | `scripts/lean4lean-check.sh` | new | todo |
| 11.5 | M11 check (fuzz campaign) | 11.1–11.4 | — | solo | todo |
Exit criterion checked: [ ]

## Gotchas (append-only; read before every wave, pasted into every brief)

Carried over from the jpeg2000-lean ledger at e8114f5 (same toolchain, same rules, same loop). Names of files and lemmas refer to that repository unless they are generic; check that one still fits before relying on it.

* Toolchain: compiled `<<<` and `^` on `Nat` call GMP — hot code uses `UInt8`/`UInt16`/`UInt32`/`UInt64` and tables (Plan §6.1). There is no Mathlib and no Batteries: `by_contra`, `split_ifs`, `List.Forall₂`, `List.flatMap_congr`, `List.Nodup.map_on`, `List.sum_eq_zero` do not exist. `bv_decide` is unusable (it relies on `Lean.ofReduceBool`); `native_decide` adds an axiom and is forbidden.
* Single-file checks: `lake env lean` does NOT apply the lakefile's options — check with `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false <file>`. It exits 0 on `sorry` (warning only); the axioms guard is what catches it. A new module importing another new, unbuilt module cannot be checked alone: concatenate the files (drop the `import` lines, but never filter imports with a `grep -v` pattern that can match a needed one) into one scratch file, or build `.olean`s in a scratch root with `lake env bash -c "LEAN_PATH=$SCRATCH:$LEAN_PATH lean --root=$SCRATCH -o X.olean X.lean"` under a top-level prefix that is not one of the project's roots. A concatenated check can pass while the module build fails — the orchestrator always rebuilds after integration.
* Hygiene guard: every non-private `theorem` in the guarded directories must be listed in `scripts/axioms.lean` or the guard fails — subagents report the `#print axioms` lines, the orchestrator adds them. `#print axioms` also works on `def`s (used for S2 on the public entry points).
* `ByteArray` in v4.36: `uget` needs a `USize` bound and core has no `ByteArray.size < USize.size` lemma — index with `get`/`set`, a `Nat` and a proof (compiled to unchecked `fget`/`fset`). Core lacks `ByteArray.size_set`/`get_set`/`getElem_push`: prove them by `cases a; simp [ByteArray.set, ByteArray.size]` + `Array.getElem_set`/`Array.getElem_push`. `(ByteArray.emptyWithCapacity n).size = 0` is `rfl`. `ByteArray.toList` is implemented with `get!` (the guard rejects it even in proofs): use `bs.data.toList`. `simp [ByteArray.size]` can loop — `have : d.size = d.data.size := rfl`. `ByteArray` has `DecidableEq` but no `Repr`.
* Byte and bit proofs: `UInt32.toNat_inj.mp`, then `simp [UInt32.toNat_add, UInt32.toNat_mul, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]`, then `omega`; write constants as `(256 : UInt32)`. Combining bytes with `+`/`*` instead of `|||`/`<<<` keeps proofs inside `omega`; for `|||`/`<<<` use `Nat.shiftLeft_add_eq_or_of_lt` + `Nat.shiftLeft_add`; masks: `UIntN.toNat_and` with the constant as `2^k - 1`, then `Nat.and_two_pow_sub_one_eq_mod`. Bit tests written as `a / 0x8000 % 2 = 1` stay in `omega`; `x &&& 2^k ≠ 0 ↔ x / 2^k % 2 = 1` via `Nat.eq_of_testBit_eq`, `Nat.testBit_and`, `Nat.testBit_two_pow`, `Nat.testBit_eq_decide_div_mod_eq`. `simp` evaluates `Nat.testBit` on numerals only through a numeral-restricted lemma. `(UInt8.ofNat n).toNat`: `simp only [UInt8.toNat_ofNat']`.
* Finite tables: `decide` over 256 `UInt32` entries hits max recursion; `decide +kernel` proves it in under a second with no extra axiom. Finite `UInt8` facts: one `decide +kernel` lemma.
* `omega` (v4.36) can hit max recursion on simple linear goals depending on argument order (`z * 1048` vs `1048 * z`); fall back to `lia`. It treats an `Int` cast of `n / v` as an opaque atom (generalise `/` and `%` first) and fails on conjunctions containing a literal `True`. For rearrangements with powers: `generalize 2 ^ m = p`, then `grind`. Give arguments to `Nat.pow_add`/`Nat.pow_succ` (an unspecified rewrite can hit a literal power like `2^33`). Unannotated `2 ^ k / 2` inside an `Int` expression may elaborate as a `Nat` cast — write `(2 : Int) ^ k`.
* Deprecated or changed in v4.36: `if_pos`/`if_neg`/`dif_pos`/`if_true` (use `↓reduceIte`/`↓reduceDIte` or `simp (disch := omega)`); `String.mk` (`String.ofList`); `String.split` returns an iterator (`.toList.map (·.toString)`); `meta` is a keyword. Total array operations: `Array.setIfInBounds`, `Array.replicate`, `Array.getD` (frame lemmas `getElem?_setIfInBounds_ne`/`_self_of_lt`, `getD_eq_getD_getElem?`). `Except` has no `BEq` — tests compare through a helper like `err? : Except ε α → Option ε`. `s!"0x{n}"` prints decimal (`Nat.toDigits 16`).
* Lean syntax traps: `x.bind f |>.map g == y` misparses (parenthesise the `|>.` chain); a `/--` docstring before `namespace` is a parse error (use `/-!`); `set_option … in` goes before the docstring; `let mut x` cannot be re-bound by `let x ← …` in the same `do` block; a multi-line structure instance in `do` needs its fields on their own lines after `{`; a structure literal as a continuation-line argument fails to parse (bind it with `let`); a `let x := …` in a theorem statement followed by a newline and `(` parses as an application (end it with `;`); a struct field named `default` shadows `Inhabited.default`; a constructor name equal to a top-level def in the same namespace shadows it; inside `namespace X.Spec` a short name resolves to the spec's definition (qualify the fast one in full).
* Proof recipes for `do`-block functions: `simp only [f]; split` rather than `unfold f; split` (`split` cannot see through `let` in an unfolded def); after `unfold`, `dsimp only` to inline the `have __do_jp` join points before `split`/`generalize`; walk a `do` block in a hypothesis with `repeat'` (not `repeat`); rewrite under a bind continuation with `simp only [lemma args]`, not `rw`; `for i in [0:n]` becomes a list loop through `Std.Legacy.Range.forIn_eq_forIn_range'` and `List.forIn_cons`; long `if m == K` chains make `split at h` hit max steps — `generalize (m == K) = b at h; cases b`. Two `if`s with different `Decidable` instances for one condition: `split <;> rename_i h <;> simp only [h, and_self, ↓reduceIte]`. `rw [if_pos (by omega)]` with a metavariable condition runs `omega` too early — `simp only [show c by omega, ↓reduceIte]`. `h ▸ hyp` rewrites everywhere — `have … := by rw [← h]; exact hyp`. `obtain ⟨-, …⟩` clears every hypothesis mentioning the witness — name it instead.
* Elaboration limits: a long `do` block of `f := f + (← expect …)` lines hits "maximum recursion depth" — split into separately typed helper functions. `exact h.data` in a record field can hit max recursion — `fun j => by simpa using h.data j`.
* Round-trip proofs for parsers (jpeg2000-lean `Spec/MarkerRoundTrip.lean`): one lemma per reader primitive (`rd_u8`, `rd_u16`, `rd_u32`, `rd_take`, …), the pattern `generalize Reader.ofByteArray (…) st = r at h ⊢`, a chain of `obtain ⟨r', h, hr⟩ := rd_u8 …`, and one closing `simp [parseX, bind, Except.bind, pure, Except.pure, Limits.check]`. Prove one direction (well-formed ⇒ parse ∘ serialise = id); "parse succeeds ⇒ well-formed" was not needed.
* Decoders generic over their bit source: write the fast decoder against an abstract bit source (`decodeWith`) so that fast = spec is proved on bit lists, and link the byte reader to the bit list once (jpeg2000-lean did this late for tag trees and had to close the link in a later phase).
* End-to-end equivalence: jpeg2000-lean composed C9 from stage-parameterised copies of the pipeline functions that equal the real ones by `rfl` (`Spec.Equiv.*_eq_with`). ANY edit to a fast pipeline function must update its skeleton in the same commit. Making a skeleton generic in a type that a `match` scrutinises breaks `rfl` (`cases x <;> rfl`). The same holds for the resource theorem: it unfolds the pipeline functions, so edits there must re-check it.
* Do not let the fast path refuse what the spec accepts (Plan §3 rule 5): jpeg2000-lean's fast path refused wide samples as `unsupported`, C9 had to be stated as a relation allowing that, and closing the gap took a second "wide" pipeline and about ten waves.
* Do not build formatted text in errors (Plan §3 rule 6): in jpeg2000-lean the S3 theorem had to bound every decimal digit of every diagnostic on every failing path, which took many waves.
* A `Limits` field can be checked through its kind (`L.check … .someKind`) as well as by name — grep for both before concluding a limit is unchecked.
* MQ coder (jpeg2000-lean Phase 2 and task 8.2a): the encoder's `B` is an 8-bit register — after a carry, `C >> 19` still holds bit 27, so loads need `% 0x100`; round trips hide a missing mask (`UInt8.ofNat` truncates), so check `B < 256` per step. The T.88 Annex H.2 test sequence (in jpeg2000-lean as `Spec.MQ.t88Encoded`/`t88Data`) equals the T.800 `FLUSH` output followed by `0xFF 0xAC`. The Qe table is packed into a 256-entry `UInt32` table indexed by the context byte (`index <<< 1 ||| mps`), so lookups need no bounds check; C2 carries the invariant `0x8000 ≤ A < 0x10000` and state indices < 47. `{ d with cx := … }` on a uniquely owned decoder compiles to an in-place byte store. Benchmark data must avoid `0xFF` followed by a byte above `0x8F` (the decoder then reads a marker and consumes nothing). `Spec.MQ.byteAt` is `List.getD` (linear): compare spec and fast only on small inputs.
* Compiled-code performance: the compiler copies a record construction into the branches of a scalar `if` and each copy allocates — keep one construction site and select scalars instead; passing loop state as separate arguments instead of a small struct removes per-iteration allocation; `Array.map` on `Array UInt32` goes through closures (hand-written loops with `fget`/`fset` are leaner); a `def` of function type is eta-expanded (`let a := build; fun u v => …` rebuilds `a` per call — wrap it in a structure); keep buffers in their own variables, not inside a record that is used later, so they stay uniquely owned; `Array.mapM` reserves its output before the first callback. Lean `Int64 /` truncates toward zero.
* Timing: time a pure `Except` computation through a `@[noinline]` forcing closure or it is evaluated outside the clock. Interpreted `#eval` runs are hundreds of times slower than compiled ones. `valgrind --tool=callgrind` works where `perf` does not; with gdb use `thread apply all` (Lean work runs on a worker thread).
* Tests: suites expose `run : IO Nat`; keep default sizes small and put large runs behind environment variables (the whole `lake exe tests` should stay under a minute). Corpus-backed suites skip when `corpus/files` is absent; CI fetches the corpus (cached) before the tests. A `Tests` module that defines `main` cannot be imported by `Tests/Main.lean` — put an exe's `main` in its own module. `IO.Process.output` with a missing command returns exit code 255 instead of throwing — check the code. Run from the repository root.
* Scripts: Python is stdlib only and run with `python3 -I`; `exec python3` at the end of a shell script skips its `trap` cleanup; `pkill -f <file>` inside a Bash call can kill its own shell; `| tee` to an unwritable target SIGPIPEs the run. `.gitignore` needs `corpus/files` without a trailing slash (a trailing slash does not match a symlink).
* Waves: commit the wave selection before fanning out, and tell every worktree subagent to `git reset --hard <selection commit>` on its own worktree branch first (worktrees can start on an old commit). Worktree subagents symlink `corpus/files` from the main checkout. Parallel agents overwrite each other's files in a shared scratch directory — give each a private subdirectory. Four simultaneous cold Lake builds overloaded the machine once: a fresh checkout can copy `.lake/build/lib` and `.lake/build/ir` from the main checkout before building. A session restart stops background subagents and they cannot be resumed: save their partial work (`git diff` of the worktree, untracked files) and start fresh agents pointing at it. The Lean MCP (`lean_*`) tools may be missing for subagents — they fall back to `lake env lean` and say so.
* Sandboxed sessions: egress may be limited to GitHub, the Lean release host and Debian mirrors (loogle and leansearch blocked — use `lean_local_search` and `exact?`); `raw.githubusercontent.com` and `gh api` work; Bash commands containing `githubusercontent` or `git/trees` substrings may be refused — put them in a script file; pushes that touch `.github/workflows/` need a token with the `workflow` scope.
* Consumers: a `Tests` glob in the library's lakefile claims the consumer's `Tests.*` modules — hence the `libraryOnly` switch (Plan §9). safe-pdf's hosted CI could not fetch the private jpeg2000-lean with its repository token; expect the same here (Blocked, below).

From the wave-0 survey of sources (2026-12-15). Each was read on the web that day; re-check a URL or a count before building on it.

* T.88: https://www.itu.int/rec/T-REC-T.88 — 02/2000, Amd 1 (encoder), Amd 2 (extended template: `EXTTEMPLATE`, `GBATX5..12`/`GBATY5..12`, only with MMR = 0, GBTEMPLATE = 0) and Amd 3 (colour) are free PDFs; 08/2018 (= ISO/IEC 14492:2019) incorporates all three, adds clause 6.8 (colour palette) and Annexes I–K (K: electronic conformance data and sample software). On the 2018 page only the 7.9 MB software ZIP (`T-REC-T.88-201808-I!!SOFT-ZST-E`) was listed as free and its contents were not inspected; the `!!PDF-E` link returned an error.
* Test streams: `github.com/ArtifexSoftware/tests` `jbig2/` (git.ghostscript.com needs a login) has `042_1.jb2` … `042_25.jb2`, `amb_1.jb2`, `amb_2.jb2`, `042.bmp`, `amb.bmp`, `index.html` (the feature of each stream: `_1` generic, `_3` MMR, `_4`–`_6` templates 1–3, `_7` custom adaptive pixels, `_8` typical prediction, `_9` striped, `_10`–`_20` symbol and text incl. Huffman and refinement/aggregation, `_21`–`_24` refinement, `_25` inverted; `amb_*` halftone), `jb2streams.zip`, `t89-halftone.zip`. No licence is stated: fetch-only. `annex-h.jbig2` and `test_jbig2dec.py` (SHA-1 of each file and of its decoded document, checked with `jbig2dec --hash`) are in the root of `ArtifexSoftware/jbig2dec`.
* More streams: SerenityOS `Tests/LibGfx/test-inputs/jbig2/` (BSD-2-Clause; about 118 JSON descriptions built by `Userland/Utilities/jbig2-from-json.cpp`, covering every segment type, Huffman flags and the extended template; pdfium_tests `third_party/jbig2` holds the same streams wrapped in PDFs); hayro-jbig2 `tests/streams` + `tests/references` (about 190 cases incl. malformed and lenient ones; crate Apache-2.0 OR MIT, licence of the assets not stated); pdf.js `test/pdfs` (`jbig2_file_header.pdf`, `jbig2_symbol_offset.pdf`, `perf_codecs_jbig2.pdf`, three `.link` files); PDFBox `pdfbox-jbig2` `src/test/resources/images`. Fuzzing seeds: the OSS-Fuzz project `jbig2dec` builds its corpus from `annex-h.jbig2` and the two zips above.
* Oracles: `jbig2dec` (AGPL; Debian and Homebrew package `jbig2dec`; `-t pbm`, `-e`/`--embedded` for a PDF-style stream with its globals, `-m`/`--hash`). pdf.js has no decoder of its own any more: since April 2026 it runs PDFium's, compiled to WebAssembly — pdf.js and PDFium are one lineage. Independent lineages: xpdf/poppler (`pdfimages`, PDFs only), PDFium, hayro-jbig2, SerenityOS. jbig2enc (Homebrew `jbig2enc`, command `jbig2`) emits generic, symbol/text and refinement coding only.
* PDF (ISO 32000-1 §7.4.7, read in full; 32000-2 not read): embedded organisation only; no file header, end-of-page or end-of-file segments; page association should be 1; `/JBIG2Globals` holds the page-0 segments and may be shared; not allowed in inline images; always 1-bit samples. The clause does NOT state the black/white convention or anything about unknown-length regions or stripes — the inversion is reader practice.

* Lake persists `-K` options: after `lake -R -KlibraryOnly=true build`, a plain `lake build tests` fails with "unknown target `tests`" until `lake -R build` reconfigures without the option. Test library mode in a scratch copy or reconfigure afterwards.
* Wave 1 had no CI; the repository has no `.github/workflows/` yet (task 0.4), so `gh pr checks` reports nothing until then.

* Hygiene guard (0.3): `native_decide` shows in `#print axioms` as `<thm>._native.native_decide.ax_1_1`, not `Lean.ofReduceBool`; `#print axioms` on an unknown name is an elaboration error (the guard fails either way). `scripts/axioms.lean` keeps two self-check theorems so the axioms step never sees "no results".
* `Error` (0.2): `ErrorKind.limitExceeded (limit : LimitKind)` carries the limit; for limit errors `a` = requested, `b` = bound. The structure stage is `Stage.segmentGraph` (`structure`, like `meta`, is a keyword and cannot be a constructor name). `Limits.check L kind n stage (offset := 0)`; `check_ok_iff` is the lemma to rewrite with.
* The scratch-root single-file recipe works with `--root=.` and the project's own `JBIG2.*` module names as long as those modules have no `.olean` in `.lake` yet. The Lean MCP tools were missing for subagents in wave 2.
* T.88 text not yet obtained: itu.int (and pdfa.org, opensource.adobe.com, developer.adobe.com) need egress approval in this sandbox. SerenityOS `JBIG2Loader.cpp` says the 2018 PDF is inside the free `T-REC-T.88-201808-I!!SOFT-ZST-E` ZIP. Every clause number in `docs/standard.md` comes from SerenityOS, jbig2dec and hayro-jbig2, not from the standard — re-check against the text when it arrives.
* Extended template (Amd 2): jbig2dec refuses files with the extended-template header bit (`0x04`), so it is no oracle there — use hayro-jbig2 (`generic_template0_ext*` streams). The size of the extended AT field is ambiguous (SerenityOS: the text announces 32 bytes, shows 24; hayro reads 12 pairs = 24 bytes) — settle from the text before 1.5. Tables 16 and 27 and Annex C omit EXTTEMPLATE (SerenityOS sets 0). SerenityOS's segment-header bit-7 mask is a 9-bit literal bug — do not copy it.
* Annex H.1 (`annex-h.jbig2`, 860 bytes): page 1 Huffman + MMR, page 2 arithmetic, page 3 refinement/aggregation; no refinement-region segments (40–43), no end of stripe, no code tables.
* Corpus (0.6): 547 files in groups `jbig2dec`, `jbig2dec-checksums`, `artifex-tests`, `serenity`, `hayro-jbig2`; `t88-annex-k` recorded `unavailable`. `test_jbig2dec.py` covers 67 files (the 27 `042_*`/`amb_*` plus the T.89 `200-*`/`600-*` streams inside `t89-halftone.zip`, extracted by the fetch script); `jb2streams.zip` duplicates the loose files. jbig2dec's checksums for `042_13`/`042_14` are `known_WHITE_PAGE_DECODED` — not a correct decode. `jbig2dec --hash` = SHA-1 over all pages as PBM P4 rasters without headers (1 = black). The SerenityOS streams do NOT cover the extended template or colour (survey was wrong); its 117 `bitmap-*.jbig2` all decode to `bmp/bitmap.bmp` (399×400). hayro expectations: 159 strict, 20 lenient, 7 must-fail, 6 memory-limit. Resolution fields of the UBC streams are 0 or garbage. ArtifexSoftware/tests has no licence file (GitHub says AGPL): fetch-only. Benchmark set lacks a 300 dpi stream and a globals stream — 0.8 should fill both.
* Producer deviations seen (for 7.4): the `042_*`/`amb_*` streams give end-of-file a page association; `042_11` sets refinement Huffman bits while SBREFINE = 0.
* `python3 -m py_compile` leaves `scripts/__pycache__` (ignored, but delete it).

## Decisions and deviations from the design document

* 2026-12-15 — Plan.md and this ledger were committed directly to `main` at the human's request (the skill's Appendix A would commit wave 0 on the first phase branch). Phase 0 still branches from `origin/main` and every later change goes through a phase PR.
* 2026-12-15 — Plan §10 lists what was decided for jpeg2000-lean and is proposed here (toolchain, no dependencies, spec-first, strict and lenient, integration before speed and hardening) and what is new (ported MQ coder, module roots `JBIG2`/`JBIG2Spec`/`JBIG2Encode`, ground rules 5 and 6, bi-level only). The loop proceeds on them; the human's confirmation or change is recorded here.
* 2026-12-15 — Wave 0 differs from jpeg2000-lean's first ledger in three ways, each from experience there: the PDF corpus is a Phase 0 task (0.8), not a Phase 6 one, because most JBIG2 lives in PDFs; page make-up and a first `decodeFile` are in Phase 3, so every later phase has a page-level differential test against jbig2dec; the Gotchas section starts with the lessons that carry over.

## Blocked / questions for the human

* Not blocking — Plan §10 "proposed, to confirm": the decisions carried over from jpeg2000-lean and the four new ones.
* Not blocking until 0.1 writes the README — the repository's licence (jpeg2000-lean and safe-pdf are MIT). No `LICENSE` file is added until the human says which.
* Not blocking until Phase 1 (task 1.5 needs it most) — the text of T.88 (08/2018): task 0.5 could not fetch it because the sandbox needs approval for `www.itu.int:443` (pending in `sbx policy approval ls`). Either approve the host (the 2018 PDF is reportedly inside the free `!!SOFT-ZST-E` ZIP, which also holds the Annex K conformance data for the `t88-annex-k` corpus group) or supply the PDF/ZIP (kept out of the repository). Until then `docs/standard.md` cites clauses from secondary sources.
* Not blocking until Phase 9 — how safe-pdf's hosted CI fetches this private repository (jpeg2000-lean task 10.1c is still blocked on the same question: a scoped read credential, or making the decoders public).

## Log (append-only; one line per integrated wave)

* 2026-12-15 — wave 0: ledger written from Plan.md §7 (12 phases, 92 tasks) and committed to `main` at the human's request; no phase branch or PR yet.
* 2026-12-16 — wave 1 (phase 0, PR #1): 0.1 (solo); none returned; commit "wave 1: 0.1 — Lake skeleton, CLAUDE.md, README stub"
* 2026-12-16 — wave 2 (phase 0, PR #1): 0.2, 0.3, 0.5, 0.6; none returned (0.5 without the T.88 text — Blocked); commit "wave 2: 0.2, 0.3, 0.5, 0.6 — limits and errors, hygiene guard, standard notes, corpus"
