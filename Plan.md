# lean-jbig2 — Project Plan

**A formally verified, fast JBIG2 decoder, written in Lean 4.**

JBIG2 decoders are C and C++ programs that parse attacker-controlled bit streams in which
dozens of size and count fields interact: symbol counts summed across dictionaries, region
offsets, strip positions, adaptive-template coordinates, halftone grids. They have one of the
worst security records of any image format. FORCEDENTRY (CVE-2021-30860), the zero-click
iMessage exploit, entered through an integer overflow in the symbol count of a JBIG2 text
region; xpdf, poppler, jbig2dec and PDFium each have a list of their own. Decoders in
memory-safe languages now exist (hayro-jbig2, in Rust), but none is proved to terminate, to
stay within a resource budget, or to compute what the standard says: no formally verified
JBIG2 decoder exists. This project builds one that is **total, memory safe, resource bounded
and proved equal to an executable specification of the standard**, and it is **fast enough to
be the decoder a PDF viewer actually ships**.

The first consumer is [safe-pdf](https://github.com/Beneficial-AI-Foundation/safe-pdf), whose
`/JBIG2Decode` images render as placeholder boxes today (safe-pdf `Plan.md` §3 rule 4:
"JBIG2 ships late, written in Lean, or not at all"). The decoder is a standalone library, so
other consumers (scanned-document archives, fax gateways, e-book readers) can use it too.

It is the sibling of [jpeg2000-lean](https://github.com/Beneficial-AI-Foundation/jpeg2000-lean)
and follows the same method. What that project learned is built into this plan (§10, §13).

---

## 1. Scope

### What we build

```
bytes → Except Error (Array Page)               -- a JBIG2 file (sequential or random access)
globals? → bytes → Except Error Page            -- an embedded stream, as PDF stores it
```

* **ITU-T T.88 (08/2018, identical to ISO/IEC 14492:2019), the full bi-level decoder**:
  * generic regions: arithmetic coding with the four templates, adaptive template pixels
    (four, or twelve with the extended template), typical prediction and skip masks; MMR
    (T.6) coding; regions of unknown length;
  * generic refinement regions: both templates, typical prediction;
  * symbol dictionaries: arithmetic and Huffman coding, height classes, refinement and
    aggregate symbols, imported and exported symbols, retained coding contexts;
  * text regions: arithmetic and Huffman coding, strips, all four reference corners,
    transposition, refined instances, all combination operators;
  * pattern dictionaries and halftone regions, including grey-scale decoding (Annex C)
    and skip masks;
  * the fifteen standard Huffman tables (Annex B) and user-supplied tables;
  * page make-up (clause 8): page information, default pixel value, combination operators,
    stripes, pages of unknown height, intermediate regions, refinement of the page.
* **All three organisations (Annex D)**: sequential file, random-access file, and the
  embedded organisation with a separate global segment stream.
* **PDF specifics** exposed for the consumer (ISO 32000 §7.4.7): the embedded organisation
  with no file header and no end-of-page or end-of-file segments, `/JBIG2Globals`, one page
  per stream, and the sample convention PDF readers apply (JBIG2 codes black as 1; a 1-bit
  PDF image sample of 0 is black).
* Output: per page a packed 1-bit-per-pixel bitmap (rows padded to bytes, most significant
  bit first) with its dimensions and declared resolution.

### What we deliberately leave out (initially)

* **Encoding**, except a small reference encoder used **only by tests and proofs** (§5.3).
* The colour extension (Amendment 3 of 2011, part of the 2018 edition: coloured text
  regions, colour palette segments, clause 6.8). PDF cannot use it: a `/JBIG2Decode` image is
  one bit per pixel by definition. Such a stream is rejected as `unsupported`, never misread.
* JBIG1 (T.82), fax transport profiles (T.89), and any container other than Annex D.
* Any `IO`, FFI or `unsafe` in the decoder.

Phase 0 writes down, feature by feature, what the 2018 edition added to the 2000 text
(Amendment 2: the extended template; Amendment 3: colour) and whether it is in scope (§10).

---

## 2. Prior art and what we take from each

| Project | What it is | What we take |
|---|---|---|
| **ITU-T T.88 (08/2018) / ISO/IEC 14492:2019** | The standard: decoding procedures (clause 6), segment syntax and control procedure (7), page make-up (8), integer coding (Annex A), Huffman tables (B), grey-scale decoding (C), file formats (D), the arithmetic coder (E, G), a datastream example and an arithmetic test sequence (H), electronic conformance data (K) | The specification itself: the Lean spec transcribes its procedures, figures and tables, clause by clause; its test streams |
| **jbig2dec** (AGPL, C, Artifex) | The decoder inside Ghostscript and MuPDF; ships a command-line tool | Differential oracle (as an external tool, never linked or copied); its test streams; its CVE list as the adversarial test agenda |
| **PDFium `fxcodec/jbig2`** (BSD, C++) | Chrome's decoder, descended from Foxit's; since 2026 also pdf.js's, compiled to WebAssembly | Performance ideas for the generic-region inner loop; a second CVE source; an oracle through pdf.js |
| **xpdf / poppler `JBIG2Stream`** (GPL, C++) | The oldest open decoder; Apple's CoreGraphics decoder, the FORCEDENTRY target, descends from it | An independent oracle through `pdfimages`; the bug classes of 2009 and 2021 as crafted test streams |
| **pdf.js `jbig2.js`** (Apache-2.0, JS, historical) | A compact pure-JavaScript decoder (a few thousand lines), shipped for years in Firefox's PDF viewer until PDFium's decoder replaced it in 2026 | Evidence that the whole format is tractable in a high-level language; its test PDFs |
| **hayro-jbig2** (Apache-2.0 / MIT, Rust) | A recent decoder in safe Rust, with a suite of about 190 feature-targeted streams and reference images | A memory-safe oracle of independent lineage; its test streams (licence of the test assets to check) |
| **SerenityOS LibGfx** (BSD-2-Clause, C++) | A decoder, a writer and `jbig2-from-json`: over a hundred test streams described in JSON, covering every segment type, Huffman coding, refinement, halftones and the extended template | Permissively licensed conformance-style streams with known intent; a model for our own reference encoder's test generator |
| **jbig2enc** (Apache-2.0, C++) | The common open encoder: generic regions, symbol dictionaries and text regions, refinement; no Huffman coding, no halftones | A generator of realistic test streams from rendered pages |
| **jpeg2000-lean** (Lean 4, this organisation) | A verified JPEG 2000 decoder; the MQ arithmetic coder of T.800 Annex C is the coder of T.88 Annex E | The method, the infrastructure (hygiene guard, corpus fetch, CI, ledger), and the **MQ coder with its proofs** (specification, fast decoder, reference encoder, round-trip and equivalence theorems), ported with provenance (§10) |
| **safe-pdf** (Lean 4, this organisation) | A verified PDF reader with pure-Lean JPEG, Flate and CCITT decoders | The consumer; its T.6 fax decoder as the starting point for MMR; its `Limits` and quarantine conventions |

---

## 3. Architecture

```
            ┌────────────────────────────────────────────────────────────────┐
 bytes ───► │ File      file header, organisation → segments     (Annex D)   │
 globals ─► │ Segment   headers, references, page association    (7.2, 7.3)  │
            │ Structure segment graph checked against Limits     (7.3, 7.4)  │
            │                                                                │
            │ MQ        arithmetic decoder                       (Annex E)   │
            │ IntDecode arithmetic integers and symbol IDs       (Annex A)   │
            │ Huffman   standard and user tables                 (Annex B)   │
            │ Mmr       T.6 two-dimensional coding               (6.2.6)     │
            │                                                                │
            │ Generic   generic region → bitmap                  (6.2)       │
            │ Refine    generic refinement region                (6.3)       │
            │ SymbolDict symbol dictionary → symbols             (6.5)       │
            │ Text      text region                              (6.4)       │
            │ PatternDict, Halftone  (with grey-scale, Annex C)  (6.7, 6.6)  │
            │                                                                │
            │ Page      page bitmap, stripes, combination        (clause 8)  │
            └────────────────────────────────────────────────────────────────┘
                                         │
                                         ▼
                              Page (packed 1-bit bitmap)
```

Every stage is a pure, total function with an explicit `Limits` argument. Stages communicate
through plain data (segment records, bitmaps, symbol arrays, Huffman tables), which keeps each
equivalence proof local.

### Ground rules (the same as jpeg2000-lean and safe-pdf's core)

1. **No `IO`, no `partial`, no `unsafe`, no `panic!`, no `!` indexing, no `sorry`** in
   `JBIG2/`, `JBIG2Spec/` and `JBIG2Encode/`. A hygiene guard greps for them in CI and checks
   `#print axioms` of every top-level theorem (only `propext`, `Classical.choice`,
   `Quot.sound`).
2. **Every loop is structurally recursive or carries a measure/fuel** justified by the input
   size or a `Limits` field: pixels of a region, symbols of a dictionary, instances of a text
   region, strips, grid cells, Huffman code bits, segments, referred-to segments.
3. **Every size and count the stream declares is checked against `Limits` before anything is
   allocated.** Counts are added and multiplied in unbounded `Nat`, then checked; a 32-bit
   sum that wraps (the FORCEDENTRY class) cannot be written in this code. Exceeding a limit
   returns `Error.limitExceeded`, never slows down unboundedly.
4. **Spec first.** Each stage has a simple executable specification in `JBIG2Spec/` and an
   efficient implementation in `JBIG2/`, with an equivalence theorem (§5).
5. **The fast decoder accepts exactly what the specification accepts.** There is no input
   that the specification decodes and the implementation refuses as `unsupported`. Widths are
   chosen so that everything `Limits` admits fits (§5.4). jpeg2000-lean left such a gap and
   closing it later cost many waves.
6. **Errors are data, not prose.** An `Error` carries a kind, a stage, an offset and at most
   a few numbers; no string is built from stream contents. The resource theorem then has no
   diagnostic text to account for (in jpeg2000-lean that accounting was most of its length).

---

## 4. The properties (what "verified" means here)

### Security — proved

| # | Property | Statement sketch |
|---|---|---|
| S1 | Memory safety | No `unsafe`, no FFI; every array and bitmap access is bounds-checked or carries a proof (the fast paths index with proved bounds, so the proofs *remove* checks). Every blit of a symbol, pattern or region is clipped to its destination, at any signed offset |
| S2 | Totality | `decode` is a total function, accepted by the termination checker, on **every** byte string |
| S3 | Bounded resources | Output size, intermediate allocation (bitmaps, retained dictionaries, Huffman tables, context arrays) and work are bounded by explicit functions of `Limits` and the input length; excess is `Error.limitExceeded` |
| S4 | No ambient authority | The library's types contain no `IO` |
| S5 | Local, visible failure | A corrupt segment yields an error value; in lenient mode the region it would have painted keeps the page's default pixel value, the rest of the page decodes, and the result says so |
| S6 | Determinism | Pure functions; no data races (parallelism is through pure `Task`s, §6) |

### Correctness — proved

| # | Property | Statement sketch |
|---|---|---|
| C1 | MQ round trip | For every decision sequence and context sequence, `mqDecode (mqEncode s) = s` (reference encoder, Annex E) |
| C2 | MQ conformance | The fast MQ decoder equals the Annex E flowchart decoder on every input, for any number of contexts |
| C3 | Integer coding | Annex A decoding inverts the reference integer encoder for every value in range and for out-of-band; the same for symbol IDs at every code length; the fast integer decoder equals the spec |
| C4 | Huffman tables | Each of the fifteen standard tables is a prefix code; the code assignment of B.3 produces a prefix code or rejects the lengths; the table-driven decoder equals the bit-by-bit decoder; decoding inverts encoding |
| C5 | Bitmap composition | The word-level combination of two bitmaps (OR, AND, XOR, XNOR, REPLACE) at any signed offset equals the per-pixel definition of clause 8.2 and changes nothing outside the destination |
| C6 | Generic regions | The fast decoder equals the specification pixel by pixel, for all four templates, every admissible adaptive-pixel position, with and without typical prediction and skip; decoding inverts the reference encoder |
| C7 | MMR | The table-driven T.6 decoder equals the bit-by-bit specification, including JBIG2's end-of-data rules; decoding inverts the reference encoder |
| C8 | Refinement regions | The fast decoder equals the specification for both templates, with and without typical prediction; decoding inverts the reference encoder |
| C9 | Symbols and text | The fast symbol-dictionary and text-region decoders equal their specifications (arithmetic and Huffman, with refinement and aggregation) on every input, errors included |
| C10 | Halftones | The fast pattern-dictionary, grey-scale and halftone-region decoders equal their specifications |
| C11 | Implementation = spec | End to end, `decode = Spec.decode` on every input: the same pages bit for bit, or both fail with the same kind of error. JBIG2 is bi-level, so there is no tolerance anywhere |
| C12 | Lossless round trip | For every page the reference encoder accepts, `decode (encode page) = page` — once with a generic region, once with a symbol dictionary and a text region. The headline theorem of the project |

### Tested, not proved

* That the specification transcribes the standard correctly: the datastream example of T.88
  Annex H.1 and the public conformance streams decode bit for bit.
* Differential agreement with jbig2dec and with at least one decoder of independent
  lineage (poppler, PDFium or hayro-jbig2) on conformance, generated and real streams.
* Robustness under fuzzing (§8).
* Speed (§6).

---

## 5. Specification strategy

### 5.1 Two implementations per stage

Each stage gets a **spec** and an **implementation** (the EverParse / safe-pdf /
jpeg2000-lean pattern):

* **Spec (`JBIG2Spec/`)** — a near-literal transcription of the standard's procedures,
  figures and tables over `List`, `Nat`, `Int` and bitmaps read pixel by pixel: obviously
  right by reading it next to the clause, slow, never used in production.
* **Implementation (`JBIG2/`)** — fixed-width integers, `ByteArray`-backed packed bitmaps,
  in-place updates, sliding context words, lookup tables.
* **Equivalence theorem** per stage (C2–C10), composed into C11.

Two lessons from jpeg2000-lean shape how these are written. Decoders are **generic over their
bit source**, so "fast = spec" is proved on bit lists and linked to the byte reader once. And
the end-to-end theorem is composed from **stage-parameterised skeletons** of the pipeline
that equal the real functions by `rfl`, so each stage theorem plugs in without re-proving the
plumbing.

### 5.2 Hard parts and how we stage them

* **Arithmetic coder and integers** (small, sharp). The MQ coder is ported from
  jpeg2000-lean with its proofs (C1, C2) and re-read against T.88 Annex E; what changes is
  the context store (up to 2¹⁶ contexts for a generic region instead of 19). On top of it
  sits Annex A: the `IAx` integer procedures (a 9-bit running context, a prefix tree of
  ranges, out-of-band) and `IAID` symbol-ID decoding. Proofs: C3, bounded reads.
* **Generic regions** (the hot loop). Spec = for each pixel, gather the template's pixels
  (the figures of 6.2.5.3 as offset lists, the four or twelve adaptive pixels substituted,
  zero outside the bitmap) into a context and decode one decision; typical prediction as written in 6.2.5.7. Implementation =
  a context register updated by shifts from the two or three rows above, with a fast path for
  the nominal adaptive positions and a general path for the rest. Proof (C6) by one
  invariant: the register equals the spec's context at every pixel. One template first, the
  other three by the same lemma shape.
* **Symbol dictionaries and text regions** (the most adversarial, the largest proof). Many
  interacting fields: height classes and delta widths, aggregate symbols built by a nested
  text-region decode with refinement, Huffman-coded collective bitmaps, export run lengths,
  symbol-ID code lengths derived from a count summed over every referred dictionary, strip
  and instance coordinates that go negative, four corners times transposition. Spec = 6.5 and
  6.4 as written, in `Int`. Implementation = the same control flow over fast components
  (C6, C8, C3, C4, C5 are reused, not re-proved). Staged: arithmetic without refinement
  first (what jbig2enc emits and most PDFs contain), then refinement and aggregation, then
  Huffman.
* **Segments and pages** (where the format's state lives). Referred-to segments with
  retention flags, three widths of segment number, page association, data of unknown length,
  stripes and pages whose height is only known at the end, dictionaries that outlive their
  page. The segment graph is validated once, before any decoding: every reference points
  backwards to a segment of an allowed type, so the control procedure needs no further
  checks and its termination is structural.
* **MMR.** T.6 as in safe-pdf's fax decoder, with JBIG2's differences (6.2.6): no end-of-line
  codes, a fixed row count, an optional end-of-block, byte alignment afterwards. safe-pdf's
  decoder mirrors MuPDF state for state; here T.6 gets a specification and an equivalence
  theorem.
* **Halftones.** A pattern dictionary cut from one generic bitmap; a grey-scale image decoded
  as Gray-coded bit planes; a rotated grid in 8.8 fixed point. The arithmetic is integer but
  the grid is attacker-sized: the work bound comes from `Limits`, not from the page.

### 5.3 A reference encoder, for tests and proofs only

A deliberately simple Lean encoder gives the round-trip theorems (C1, C3, C4, C6–C8, C12), an
endless supply of valid streams for property tests, and fuzzing seeds. Every coded procedure
of JBIG2 is "form a context, code one decision", so each encoder is the mirror of its
specification decoder and costs little. It covers what no public encoder emits (Huffman text
regions, refinement, halftones, every template, every corner), which is where decoders are
least tested. It never ships in the library's public API.

### 5.4 Numbers

* JBIG2 has no real arithmetic: no floating point, no fixed-point transforms, no tolerance.
  Every theorem is an equality.
* The standard's fields are signed and unsigned 32-bit integers and its procedures add them
  freely. The specification computes in `Int` and `Nat`, where nothing wraps. The
  implementation uses fixed-width integers only where a bound **proved from `Limits`** shows
  they cannot overflow, and `Limits` is chosen so that this covers every admitted input
  (ground rule 5).
* Bitmaps are packed, one bit per pixel, rows padded to a byte, and addressed by `Nat`
  indices with proofs.

---

## 6. Performance strategy ("fast")

**Target** (measured, not assumed): on the benchmark set (§8), single-threaded decode within
**2×** of jbig2dec. Phase 0 measures jbig2dec on the benchmark set so the target is a list of
numbers, not an adjective. JBIG2 is far lighter than JPEG 2000 (one bit per pixel, no
transform), so this target is expected to be reachable without heroic work; the order of the
phases (§7) reflects that.

Techniques (each one with its equivalence proof, so speed never costs correctness):

1. **No GMP in hot loops.** `Nat`/`Int` arithmetic is arbitrary precision; compiled `<<<` and
   `^` on `Nat` call GMP. Hot code uses `UInt8`/`UInt16`/`UInt32`/`UInt64` and tables.
2. **Packed bitmaps, uniquely owned.** Rows live in a `ByteArray`; updates are in place; the
   code is written so the compiler sees uniqueness (buffers are never kept inside a record
   that is still used).
3. **Sliding contexts.** The generic and refinement inner loops keep the context in a
   register and shift in bits from the rows above a byte at a time, instead of reading up to
   sixteen pixels per decision.
4. **MQ step without allocation.** The decoder step of jpeg2000-lean's speed phase (scalar
   selection, in-place renormalisation, a 256-entry packed probability table indexed by the
   context byte) is the starting point, not a later optimisation.
5. **Typical prediction as a row copy**, and skipped rows never enter the arithmetic decoder.
6. **Word-level blits.** Symbols, patterns and regions are combined into their destination
   whole bytes or words at a time with shifts (C5), not pixel by pixel. Text pages are
   thousands of small blits.
7. **Shared symbols.** A dictionary exports references to bitmaps, never copies; importing a
   dictionary of ten thousand symbols allocates one array.
8. **Huffman lookup tables with a proof field**, as safe-pdf's Inflate.
9. **Parallelism.** Pages of a file are independent given the global segments: decode them
   with `Task.spawn` over pure functions. Inside a page, segments depend on each other and
   stay sequential. In a PDF each image is one page, so parallelism is the consumer's.
10. **Profiling loop.** macOS `sample` / Linux `perf` or `callgrind` on the compiled benchmark
    binary every performance wave; the benchmark history is kept in the ledger.

---

## 7. Phased roadmap

Each phase ends at a milestone with a checkable exit criterion; each phase is one PR.

| Phase | Content | Milestone (exit criterion) |
|---|---|---|
| **0 — Infrastructure** | Lake project (Lean v4.36.0, no dependencies), `CLAUDE.md`, ledger, hygiene guard, CI (Linux + macOS), test runner, conformance and benchmark corpora fetched by SHA-256, JBIG2 streams extracted from PDFs, jbig2dec baseline timings, `Limits` and `Error`, the scope note on the 2018 edition | **M0**: CI green; `scripts/fetch-corpus.py --check` verifies every file; jbig2dec baseline numbers recorded |
| **1 — Containers and segments** | Byte and bit readers; file header and the three organisations; segment headers; region, page and end-of-stripe records; the data header of every segment type; validation of the segment graph against `Limits` | **M1**: every corpus stream parses to a segment list identical to an independent walker's; parse ∘ serialise round trip proved for segment headers and the fixed-layout data headers |
| **2 — Arithmetic and integer coding** | MQ specification (Annex E), fast decoder and reference encoder, ported from jpeg2000-lean; integer and symbol-ID coding (Annex A) | **M2**: C1, C2 and C3 proved; the arithmetic test sequence of Annex H.2 decodes; 10⁶ random round trips; decoder throughput measured |
| **3 — Bitmaps, pages and generic regions** | Packed bitmaps and combination; generic regions (four templates, adaptive pixels, typical prediction, skip); MMR; page information, stripes and page make-up for immediate regions; a first `decodeFile` | **M3**: C5, C6 and C7 proved; every corpus stream that uses only generic regions decodes to pages bit-identical to jbig2dec |
| **4 — Refinement and Huffman** | Generic refinement regions; intermediate regions; the standard Huffman tables and user tables | **M4**: C4 and C8 proved; every corpus stream within the segment types supported so far is bit-identical to jbig2dec; random refinement and Huffman streams from the reference encoder decode identically in spec and implementation |
| **5 — Symbols and text** | Symbol dictionaries and text regions, arithmetic and Huffman, with refinement and aggregation; the reference encoder for both | **M5**: C9 proved for the arithmetic path without refinement, the rest tested against the spec; every corpus stream without halftones is bit-identical to jbig2dec |
| **6 — Halftones** | Pattern dictionaries, grey-scale decoding, halftone regions | **M6**: C10 proved; every conformance stream and the Annex H.1 example decode bit-identically to jbig2dec and to the published reference bitmaps and checksums |
| **7 — Embedded streams and the public API** | The embedded organisation with global segments, multi-page and random-access files, the consumer API, PDF conventions; the PDF-extracted corpus; recorded deviations | **M7**: every stream of the PDF-extracted corpus decodes through `decodeEmbedded` bit-identically to jbig2dec and to a decoder of independent lineage, or its deviation is recorded and agreed |
| **8 — Equivalence end to end** | C9 completed for refinement, aggregation and Huffman; C11 composed from the stage theorems; C12 with the reference encoder; the S3 resource theorem | **M8**: C9 (all paths), C11, C12, S2 and S3 proved, axioms clean, T.88 (08/2018) audit complete |
| **9 — safe-pdf integration** | Lake dependency of safe-pdf (pinned commit; a safe-pdf Decisions entry), `Quarantine.JBIG2` adapter (`/JBIG2Globals`, dimensions, sample convention, `/Decode`, `/ImageMask`), worker path, source PDFs with JBIG2 images | **M9**: safe-pdf renders every JBIG2 image of its corpus, matches MuPDF/pdf.js within the image tolerance, no placeholder boxes for JBIG2 |
| **10 — Speed** | The techniques of §6, profiled; parallel page decoding | **M10**: the §6 target met on the benchmark set, with numbers in the ledger |
| **11 — Hardening** | Fuzzing (mutation of conformance and corpus streams and of reference-encoder output, public fuzzing corpora as seeds, a crafted stream for every CVE class of §8), lenient mode with its conservativity theorem (lenient = strict on valid streams), independent kernel re-check (lean4lean, as safe-pdf) | **M11**: no crash or limit escape in N CPU-hours of fuzzing; every CVE-class stream rejected or bounded |

**Later**: the colour extensions if a consumer meets them; a verified production encoder
(lossless generic and symbol coding; a JBIG2 encoder that can prove it substitutes no symbol
would answer the 2013 Xerox incident, where a lossy encoder silently replaced digits);
decoding only the visible part of a page for deep zoom.

Phases 1 and 2 are independent and can run in parallel. Phase 3 needs 2 for arithmetic
regions and 1 for pages; its bitmap and MMR tasks need neither. In Phase 4, Huffman needs
only the bit reader. Phase 5 needs 3 and 4; Phase 6 needs 3. Proof tasks of Phase 8 can start
on any stage once its specification and implementation exist.

**Delivery order.** Integration (Phase 9) comes straight after end-to-end equivalence, before
speed and hardening. jpeg2000-lean began with the opposite order and the human reversed it
(2026-11-26): the consumer needs the verified decoder first, and a decoder that already meets
§6's ground rules is usable before it is tuned.

---

## 8. Testing and evaluation

1. **The standard's own example**: the datastream of T.88 Annex H.1 (shipped by jbig2dec
   as `annex-h.jbig2`), which exercises most segment types in a few kilobytes, and the
   arithmetic-coder test sequence of H.2 (already a known-answer test in jpeg2000-lean).
2. **Conformance streams**, downloaded by SHA-256 into a git-ignored `corpus/` with a
   committed manifest, licence checked before any file is committed: the 27 streams of
   jbig2dec's test suite (`042_1` … `042_25`, `amb_1`, `amb_2`, one feature each, with their
   base bitmaps and jbig2dec's checksums of the decoded pages; no licence stated, so
   fetch-only); the electronic conformance data of T.88 Annex K; the JSON-described streams
   of SerenityOS (BSD-2-Clause); the streams and reference images of hayro-jbig2.
3. **Differential**: `jbig2dec` on every stream, and a decoder of independent lineage on
   every PDF-extracted stream (`pdfimages` from poppler, hayro-jbig2, or PDFium through
   pdf.js; each skipped cleanly when missing), comparing page bitmaps bit for bit. A walker
   written independently in Python checks segment structure. The corpus is classified by the
   segment types each stream uses, so every phase from 3 on has a differential test of its
   own.
4. **PDF corpus**: JBIG2 images extracted from real PDFs with their global streams (scanned
   books and government documents, the test PDFs of pdf.js, PDFBox and others) — the reason
   this library exists; built together with safe-pdf's corpus.
5. **Generated streams**: jbig2enc over rendered pages, in generic, symbol and refinement
   modes, to get realistic streams with known sources; our reference encoder for everything
   jbig2enc does not emit.
6. **Benchmark set**: a fixed list of streams covering generic and symbol-coded pages, MMR,
   halftones, 300 and 600 dpi, single and multi page, with and without globals.
7. **Property tests**: random bitmaps through the reference encoder (every template, corner,
   operator and coding mode it supports) → decode with spec and implementation → compare.
8. **Fuzzing**: mutation fuzzing of all corpora through the compiled decoder with `Limits`
   tight and loose. Crashes are impossible by construction (S1, S2), so the fuzzer hunts for
   limit escapes, slow paths and disagreements with the specification and with jbig2dec.
9. **Adversarial streams**: one crafted stream per historical bug class — a symbol count that
   overflows when summed across dictionaries (FORCEDENTRY, CVE-2021-30860; the same bug in
   xpdf and poppler, CVE-2022-38171 and CVE-2022-38784), a dictionary with no new symbols or
   an oversized export run (CVE-2009-0195, CVE-2009-0196), instances and regions composed far
   outside their destination (CVE-2017-7976, CVE-2020-12268), adaptive pixels outside the
   allowed window, a refinement reference of the wrong size, a grey-scale image or halftone
   grid of 2³² cells (CVE-2016-9601), user Huffman tables that are over-subscribed, empty or
   huge (CVE-2017-7975), MMR data that never advances (CVE-2009-1183), nesting that recurses
   without bound (CVE-2019-9543, CVE-2019-9545), segment references that point forwards or in
   a cycle, a page of unknown height with no end-of-stripe, a huge region in a tiny page.
   Each must be rejected or decoded within limits.

---

## 9. Integration with safe-pdf

* safe-pdf's filter pipeline already stops at `/JBIG2Decode` and returns
  `Decoded.image .jbig2 parms bytes` (safe-pdf `Core/Filter.lean`, F5); its
  `Raster/Image.lean` decodes DCT, CCITT and JPX through `SafePdf.Quarantine.*`. A new
  `Quarantine.JBIG2` adapter resolves `/JBIG2Globals` from `/DecodeParms`, calls
  `JBIG2.decodeEmbedded limits globals bytes`, re-validates the page dimensions against the
  image dictionary, converts to the PDF sample convention, and returns one-bit samples to the
  same code path the CCITT decoder feeds (`/Decode`, `/ImageMask` stencils, masks). §7.4.7 of
  the PDF standard does not state the sample convention; readers invert the decoded bits, and
  the adapter is checked against MuPDF and pdf.js on real pages rather than against the text.
* safe-pdf's `Limits` map onto this library's `Limits` (image area, total decoded bytes).
* The decode runs inside safe-pdf's confined worker like every other render.
* Record the decoder as a Lake dependency in safe-pdf's Decisions ledger, pinned by full Git
  revision. Follow jpeg2000-lean for checkout and CI access (HTTPS Git, `libraryOnly` set
  to `true`) and for the release archive at the pinned revision. Both packages use `leanprover/lean4:v4.36.0`; the decoder has no transitive Lake
  dependencies. From the first commit the decoder's module roots are its own (`JBIG2`,
  `JBIG2Spec`, `JBIG2Encode`), so they cannot collide with safe-pdf's or jpeg2000-lean's
  (whose roots are `JPEG2000`, `Spec`, `Encode`), and its test, benchmark and fuzz targets
  sit behind a `libraryOnly` switch (jpeg2000-lean had to add that switch after its test
  glob claimed the consumer's `Tests.*` modules).

### Integration checks

1. Start from safe-pdf main. Pin the decoder by full Git revision, lock it with Lake and
   record the dependency decision. Exercise the public API from the consumer.
2. Route every place an image stream can carry the filter through the pure adapter in the
   existing worker: image XObjects, stencil masks, soft and explicit masks (the filter is not
   allowed in inline images). Validate the
   dictionary's dimensions against the page information segment before allocating. Carry
   safe-pdf's image-area and byte budgets through decoding and compositing.
3. Test the sample convention with and without `/Decode [1 0]`, stencil polarity, shared and
   absent global streams, a stream whose page is larger or smaller than the dictionary says,
   a stream that wrongly carries a file header (pdf.js keeps such a file in its tests), and a
   filter chain with a filter in front of the codec.
4. Feed pinned **source PDFs** to the safe-pdf worker and check each placement against the
   page reference at a fixed view and tolerance. A comparison of extracted streams alone
   cannot establish M9.

---

## 10. Decisions and open questions

**Carried over from jpeg2000-lean (decided there by the human, 2026-11-25 and 2026-11-26;
proposed here, to confirm with this plan):**
- Lean 4.36.0, no Lake dependencies (the same toolchain as safe-pdf and jpeg2000-lean, so
  safe-pdf can depend on this library without anything transitive); the same hygiene rules.
- Spec-first with per-stage equivalence theorems; a reference encoder for round-trip proofs.
- Strict and lenient modes; lenient is conservative (= strict on valid streams).
- safe-pdf integration immediately after end-to-end equivalence (§7 "Delivery order").

**New in this plan (proposed, to confirm):**
- **The MQ coder is ported, not depended on.** The specification, fast decoder, reference
  encoder and the proofs of C1 and C2 are copied from jpeg2000-lean at a recorded commit into
  this repository's namespaces and re-read against T.88 Annex E. A Lake dependency on
  jpeg2000-lean would break the no-dependencies rule and give safe-pdf two paths to one
  package.
- **Module roots `JBIG2`, `JBIG2Spec`, `JBIG2Encode`** and the `libraryOnly` switch from
  Phase 0 (§9).
- **Ground rules 5 and 6** (§3): no gap between what the fast decoder and the specification
  accept; errors carry no formatted text.
- **The 2018 edition, bi-level only**: the extended template of Amendment 2 is in scope;
  the colour extension of Amendment 3 is out of scope and rejected as `unsupported`.

**Decided 2026-12-16**
- The repository uses the [MIT License](LICENSE). External corpus files retain their own terms.
- safe-pdf fetches this library the same way it fetches jpeg2000-lean (§9).

- Apply both absolute and input-relative work limits per segment (see `docs/api.md`).
- Reject the pre-standard `042_13` and `042_14` encodings in both modes. Compatibility
  remains unplanned unless a human explicitly requests it.
- Keep the verified T.88 (08/2018) PDF in `docs/` under its own terms. Complete the
  [specification audit](docs/spec-audit.md) before M8.

**Open — revisit at the marked milestone:**
- *The sample convention in PDF* (M7): confirmed against two readers, since the PDF standard
  is silent.
- *The second oracle* (M0): which decoder of independent lineage is practical in CI
  (poppler's `pdfimages` reads only PDFs; hayro-jbig2 needs a Rust toolchain).
- *A shared MQ package* (M2): once both decoders exist, whether the MQ coder should move to
  a package of its own that both depend on.
- *How much of symbols and text to prove before M5* (M5): the arithmetic path without
  refinement certainly; refinement, aggregation and Huffman are tested at M5 and proved by
  M8.
- *What real PDFs violate* (M7): the PDF corpus decides which deviations the strict decoder
  tolerates, each recorded in `docs/deviations-from-spec.md`.

---

## 11. Risks

| Risk | Mitigation |
|---|---|
| The symbol-dictionary and text-region equivalence proof is long | The control flow is shared between spec and implementation and only the components differ; components are proved first and reused; arithmetic without refinement first; tested equivalence before proved equivalence |
| The specification transcribes the standard wrongly (the proofs cannot see this) | Annex H example; conformance streams; two oracles of different lineage; the reference encoder exercises paths no public encoder emits |
| Few public streams use Huffman text regions, refinement or halftones | The reference encoder generates them; differential testing of those generated streams against jbig2dec |
| Real files violate the standard (encoder bugs, PDF producers) | The PDF corpus decides; lenient mode with a conservativity theorem; every accepted deviation recorded |
| Lean code too slow on dense generic regions | The MQ step and sliding contexts are in the first implementation; profile from Phase 3; the benchmark set has 600 dpi pages |
| The S3 resource theorem balloons | Ground rule 6 (no diagnostic text); allocation and loop-work bounds only; stated per stage and composed |
| Scope creep into colour extensions or encoding | Bi-level decoding is the line; anything else needs a Decisions entry |
| Conformance data licence | Fetch by hash; commit only manifests |

---

## 12. Repository layout

```
lean-jbig2/
  Plan.md  progress.md  CLAUDE.md  README.md
  lakefile.lean  lean-toolchain
  JBIG2.lean                   -- umbrella
  JBIG2/
    Limits.lean  Error.lean  Bytes.lean (byte and bit readers)  Bitmap.lean
    Segment.lean  File.lean  Region.lean  PageInfo.lean  SegmentData.lean  Structure.lean
    MQ.lean  IntDecode.lean  Huffman.lean  Mmr.lean
    Generic.lean  Refine.lean  SymbolDict.lean  Text.lean  PatternDict.lean  Halftone.lean
    Page.lean  Decode.lean     -- page make-up; the public API
  JBIG2Spec.lean  JBIG2Spec/   -- executable specs + theorems (same rules)
  JBIG2Encode.lean  JBIG2Encode/ -- reference encoder (tests and proofs only; same rules)
  Tests/  Bench/  Fuzz/        -- behind the libraryOnly switch
  scripts/                     -- hygiene guard, corpus fetch, differential, benchmarks
  corpus/manifest.json         -- files fetched by SHA-256, git-ignored
  docs/                        -- T.88 edition and scope, corpus, deviations, performance
```

---

## 13. How the work runs

The same machinery as jpeg2000-lean and safe-pdf: a `CLAUDE.md` with the commands and rules, a
`progress.md` ledger (tasks with `Needs`/`Owns`, gotchas, decisions, log) and the `/next-wave`
loop running parallel subagents in worktrees, one PR per phase. The ledger starts with the
gotchas of jpeg2000-lean that carry over (the toolchain's quirks, proof recipes, the MQ
coder's traps, how waves fail), so the first wave does not rediscover them.

Realistic size: smaller than jpeg2000-lean. There is no wavelet, no quantisation, no colour
and no tolerance, and the arithmetic coder arrives proved. Expect on the order of 15–25 waves
to M9, with symbols and text (Phase 5) and end-to-end equivalence (Phase 8) the longest.

### First steps (Phase 0)

1. Agree this plan (scope, the properties, the decisions of §10).
2. `CLAUDE.md`, `lean-toolchain`, `lakefile.lean`, hygiene guard, corpus fetch and CI copied
   and adapted from jpeg2000-lean.
3. Corpus manifest: the Annex H example, the conformance streams of §8.2, a benchmark set,
   JBIG2 images extracted from PDFs; fetch script with SHA-256 checks.
4. jbig2dec baseline timings on the benchmark set → the §6 target as numbers.
5. Ledger with Phases 0–11 broken into tasks of at most a few files each.
