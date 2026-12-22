# What lean-jbig2 verifies

For **any input bytes**, the production decoder and the executable Lean
specification return the same pages or the same error when given the same
limits and options. This covers standalone files and embedded image streams,
including optional globals, invalid data and resource refusals. No assumption
that the input follows T.88 is needed.

The comparison is exact at the [decoder API](api.md). For a successful file
it includes the number and order of pages. For each page it includes its
number, page information, default pixel, raster dimensions and every visible
pixel. Bits beyond the width in the last byte of each packed row are outside
the comparison. On failure it includes **every error field**, including the
stage, byte offset and numeric details.

Three kinds of evidence support different conclusions.

- **Proofs** relate Lean functions, including the production decoder, the
  specification, the reference encoders and the resource accounting.
- **[Standards review](spec-audit.md)** checks the specification and shared
  code against the published T.88 (08/2018) procedures, diagrams and tables.
  Lean does not check that the transcription captures the intended standard.
- **[Tests](#test-evidence)** check particular streams and compiled programs
  against published images, independent readers and expected diagnostics.

## The public theorems

[`JBIG2.c11_embedded`](../JBIG2Spec/C11.lean) states the following equality
for every `L`, `globals`, `data` and `opt`.

```lean
(decodeEmbedded L globals data opt).map Page.toSpec =
  Spec.decodeEmbedded L globals data opt
```

`Except.map` applies [`Page.toSpec`](../JBIG2Spec/Decode/Stored.lean) only
on success. Errors pass through unchanged. `JBIG2.c11_file` does the same
for the array of pages. For example, a reference that strict mode rejects
may be accepted in lenient mode. The theorem applies separately to each
choice of options.

[`JBIG2.c12_generic_file` and its three companion theorems](../JBIG2Spec/RoundTrip.lean)
start with a page instead of bytes. **If the reference encoder returns
bytes**, strict decoding with the original limits succeeds and recovers
that page under the same comparison. This is the only premise. The four
cases pair two encoders with two formats.

| [Encoder](../JBIG2Encode/Encode.lean) | Sequential file, exactly one page | Embedded stream, no globals |
|---|---|---|
| `encodeGeneric` writes one full-page generic region | `c12_generic_file` | `c12_generic_embedded` |
| `encodeSymbols` writes one full-raster symbol and draws it once in a text region | `c12_symbols_file` | `c12_symbols_embedded` |

These are reference constructions. Encoding can fail, for example when
the page exceeds the limits or its required combination operator cannot
produce the target pixels. C12 does not cover other encoders, recover an
original document from a lossy image, or reproduce the input byte sequence.

## How the proof fits together

The [production library](../JBIG2/Decode.lean) uses packed bitmaps,
fixed-width arithmetic and lookup tables. The [specification](../JBIG2Spec/Decode.lean)
uses simpler representations such as lists of bits and individual pixels.
Proofs relate the two representations, the unread input and the state
carried into later operations. The public pipeline supplies the local
hypotheses in the table below or returns matching errors at its checks.

The two pipelines share code, including framing, graph validation and page
selection. An error in shared logic could affect both. Separate proofs cover
[header serialization](../JBIG2Spec/SegmentRoundTrip.lean),
[segment data headers](../JBIG2Spec/SegmentDataRoundTrip.lean) and
[embedded ordering](../JBIG2/EmbeddedOrder.lean). These and the
[clause map](standard.md) help locate the checks for a specific field.

### Correctness claims

The identifiers follow [Plan §4](../Plan.md). Some stage theorems compare
success values and whether decoding failed, dropping error details. C11
uses the diagnostic specification to retain the full public result.

| ID | What Lean checks | Proofs and conditions |
|---|---|---|
| C1 | MQ arithmetic decoding recovers every encoded decision given the same initial contexts and context sequence. | [`roundTrip`, `roundTripT88`, `roundTripFresh`](../JBIG2Spec/MQRoundTrip.lean) cover the basic, terminated and fresh-context forms. |
| C2 | Fast and Annex E MQ decoders produce the same decisions for arbitrary bytes, context counts and context requests. | [`decodeFresh_eq`](../JBIG2Spec/MQEquiv.lean). General equivalence to the informative Annex G variant is outside the proof. |
| C3 | Arithmetic integers, the out-of-band marker and symbol IDs round-trip. The fast and specification decoders agree within the supported layouts. | [Integer inversion](../JBIG2Spec/IntCodeRoundTrip.lean) requires magnitude ≤ 4436 + 2³² − 1 or the marker, and an ID below 2ᴸ for width L. Inversion covers any L. [Fast ID agreement](../JBIG2Spec/IntCodeEquiv.lean) requires L ≤ 63, enforced by segment checks. |
| C4 | [All 15 standard Huffman tables](../JBIG2Spec/HuffmanTables.lean) are prefix-free. Successful [code assignment](../JBIG2Spec/Huffman.lean) gives a prefix-free table. | For assigned tables [fast lookup](../JBIG2Spec/HuffmanEquiv.lean) agrees on value and remaining bits. [Successful encoding](../JBIG2Spec/HuffmanRoundTrip.lean) decodes to the value and preserves the suffix. Individual fields can have narrower legal ranges. |
| C5 | Packed composition matches the pixel definition for OR, AND, XOR, XNOR and REPLACE at any signed offset. Pixels outside the translated source stay unchanged. | [`c5_combine` and `c5_frame`](../JBIG2Spec/CombineEquiv.lean). |
| C6 | [Generic decoding](../JBIG2Spec/GenericEquiv.lean) agrees from related MQ states across ordinary and extended templates, prediction and skip. | [Inversion](../JBIG2Spec/GenericRoundTrip.lean) needs validated parameters, a well-formed bitmap of matching dimensions and zero at skipped pixels. |
| C7 | Table-driven MMR agrees with the bit decoder, including remaining input and optional or mandatory end-of-facsimile-block markers. | [MMR proofs](../JBIG2Spec/MmrEquiv.lean) assume the size check passes. For fast inversion the bitmap must be well formed. Preserving an arbitrary appended suffix requires the marker. |
| C8 | [Refinement decoding](../JBIG2Spec/RefineEquiv.lean) agrees from related MQ states for both templates with or without prediction. | [Inversion](../JBIG2Spec/RefineRoundTrip.lean) needs validated parameters and a well-formed target of matching dimensions. |
| C9 | Arithmetic and Huffman text and dictionaries agree with diagnostic and checked procedures, including refinement, nested aggregation and collective bitmaps. | [Four region theorems](../JBIG2Spec/C9.lean) relate the full diagnostics to the fast result and recover checked observations after erasing diagnostics. Huffman paths require valid assigned codes for selected tables. |
| C10 | Pattern dictionaries, gray-scale planes and halftone rendering agree on results or failure. | [`c10_patternDict_fast_eq`, `c10_grayScale_fast_eq`, `c10_halftone_fast_eq`](../JBIG2Spec/HalftoneEquiv.lean) require the corresponding bitmap size check for MMR. |
| C11 | [Public decoder agreement](../JBIG2Spec/C11.lean) includes all page observations and errors. | Every input, every option setting and every choice of limits. |
| C12 | [Lossless page round trips](../JBIG2Spec/RoundTrip.lean) cover both reference encoders and both output formats. | Successful encoding, then strict decoding at the same limits. |

### Safety and resources

| ID | Guarantee | Evidence and boundary |
|---|---|---|
| S1 | Library code uses checked access or proofs of bounds. Bitmap composition clips to the destination. | Lean's safe definitions and the [source guard](../scripts/hygiene.py) exclude project unsafe code, unchecked indexing, panic calls and foreign declarations. [C5](../JBIG2Spec/CombineEquiv.lean) proves the pixel behavior. This relies on the standard library and runtime for native execution. |
| S2 | The audited decoders terminate in Lean's logic for every finite input, including malformed data. | The kernel checks recursion and its decrease proofs. The [closure audit](totality.md) inspects actual dependencies of these functions. A returned error is a result. |
| S3 | Output, live payload at reached segment boundaries and cumulative modeled work and allocation are bounded, including paths that fail. | [`s3_decodeFile` and `s3_decodeEmbedded`](../JBIG2Spec/Resources.lean) relate metered calls to the production result and bound costs by functions of limits and input bytes. See [formulas and units](resources.md). |

A successful file decode returns at most `maxPages` pages. An embedded success returns one.
At every reached walk boundary, stored payload plus open page buffers
fits `maxRetainedBytes`, and emitted rasters plus open buffers fit
`maxDecodedBytes`. Returned rasters also fit `maxDecodedBytes`. Packed
size counts whole bytes per row, so a 9 × 3 page uses six bytes.
Code tables have separate bounds.

A reached limit check rejects a request **above** its bound with
`limitExceeded`. An earlier failure can prevent later checks. For a
segment with `d` data bytes, the work check uses
`min(maxWork, workBase + d × workPerByte)`. Dictionary loops also have
[structural limits](audit/symbol.md#resource-policy).

For the whole call, the proofs bound the sum of modeled work and allocation
by `fileCap L B` or `embeddedCap L B`. Here `L` is the caller's limits and
`B` includes every input byte, including globals. The meters count loop and
decoder operations, packed and context bytes, slots and list cells.
The units cannot be converted directly into peak heap bytes or seconds.
They exclude supplied inputs, shared fixed tables, native stack, object
overhead, capacity rounding and machine arithmetic costs. Applications
must choose [limits](../JBIG2/Limits.lean) and enforce process budgets.

The public functions are pure and deterministic (Plan S4 and S6).
The [local recovery API](api.md#recovering-independent-regions) implements
S5 for safely framed payload errors. Its [conservativity proofs](../JBIG2Spec/Recovery.lean)
preserve strict successes with an empty issue array and rule out skipping
unsupported features or resource-limit errors. The report carries a proof
of its segment-count bound. The S3 meter above covers the original file and
embedded decoders. It does not measure the diagnostics or speculative
storage of the optional entry points.
[Lenient options](api.md#options-decodeoptions) enable specific tolerances.
They do not guarantee success whenever strict decoding succeeds. One
[retention test](deviations-from-spec.md#5-what-the-two-presets-accept)
needs 12 retained bytes in strict mode and 18 under the raw lenient preset.
The [strict-first entry points](api.md#preserving-strict-successes) preserve
every strict success. The [proofs](../JBIG2Spec/Lenient.lean) also give the
exact retry result on strict failure and agreement with the corresponding
sequence of specification calls. The two calls each have the same limits.

## Test evidence

The [T.88 review](spec-audit.md) records the audited revision and the
coverage of each clause. The [full run at `6667854`](deviations-from-spec.md#6-reproduction-and-results)
passed all 37 suites. These figures describe that run.

- **Published examples.** All three [Annex H.1 pages](annex-h-audit.md)
  matched the published figures and reference bitmaps. The distinct
  [Annex K attachments](annex-k-audit.md) produced two matching pages
  from TT9 and TT10, seven expected failures and one colour exclusion.
- **External readers.** The standalone comparison covered 374 streams.
  It recorded 257 agreements with jbig2dec, including paired failures,
  116 known differences and one Lean-only refusal check because the
  external reader did not terminate on that input.
- **PDF images.** Of 160 extracted streams, 154 decoded strictly, two
  needed lenient mode and four had documented refusals. The comparisons
  with jbig2dec and Poppler had no unexplained results. One decoded
  page had dimensions inconsistent with the PDF dictionary.

These outcomes do not certify profile conformance, acceptance of all valid
streams under finite limits or rejection of all malformed streams. Colour
rendering is excluded. For PDF use the [consumer API](api.md) to check
dimensions and convert samples. C11 ends at the JBIG2 page, before PDF
rendering. Benchmark targets, fuzz coverage and independent kernel
rechecking are separate from these claims.

The [separate Hayro comparison](../scripts/check-hayro.py) checks all
161 pages of the 159 strict streams against four pinned reference PNGs,
including the declared crops. The Lean test suite itself compares BMPs
and leaves PNG inflation to this Python check.

See the [M10 measurements](performance.md#m10-verification-at-6aac39a) and
[M11 campaign](fuzzing.md) for timings, coverage and reproduction.
The independent replay at `69cac37` checked 20,976 declarations in
all 215 tracked library modules.

## Reproduce the checks

Use the pinned `leanprover/lean4:v4.36.0` toolchain and an authentic checkout.
There are no Lake package dependencies. From the repository root run

```sh
lake build
lake build tests
lake exe tests
scripts/check-hygiene.sh
```

At `f09eef8` the default run passed 37 suites with the corpus present.
The [guard](../scripts/check-hygiene.sh) scanned sources, checked
2,028 registered declarations for allowed axioms and traversed 6,177
logical dependencies including the public decoders. Counts change with
the revision. To inspect a statement and selected dependencies directly, run

```sh
lake env lean --stdin <<'LEAN'
import JBIG2Spec
#print JBIG2.c11_embedded
#print axioms JBIG2.c11_file
#print axioms JBIG2.c12_symbols_embedded
#print axioms JBIG2.Resources.s3_decodeFile
LEAN
```

Corpus-backed checks can skip when data or external tools are absent.
For the full comparison, install jbig2dec and Poppler tools (`pdfimages`,
`pdftotext`, `pdftoppm`), follow the [corpus instructions](corpus.md)
and inspect skip messages. The fetcher verifies sizes and SHA-256 hashes.

```sh
python3 -I scripts/fetch-corpus.py
python3 -I scripts/fetch-corpus.py --check
JBIG2_CORPUS=1 lake exe tests
python3 -I scripts/check-annex-h.py
python3 -I scripts/check-annex-k.py
lake build page-dump
python3 -I scripts/check-hayro.py
```

## Independent kernel replay

After `lake build`, run `scripts/lean4lean-check.sh --strict`. The Linux
CI job uses this mode. The [checker script](../scripts/lean4lean-check.sh)
pins lean4lean and Batteries by commit and archive SHA-256 and builds them
in a separate directory. They are not Lake dependencies of the decoder.
The script enumerates the source modules of all three libraries and requires
their built artifacts. It checks each exact module name, including umbrella
modules, against its imports. A missing object, mismatch, rejection, crash
or timeout fails the check.

Replay rechecks safe, total declarations using another implementation of
the kernel. That implementation shares design and assumptions with Lean's
kernel. Its result says nothing about generated native code.

## Trust assumptions

Lean checks proof terms with its kernel. The [axiom registry](../scripts/axioms.lean)
allows only `propext` (propositional extensionality), `Classical.choice`
and `Quot.sound` (quotient soundness). The guard checks that public
theorems in the decoder and specification trees appear in the registry.
It rejects proof placeholders and native evaluation as proof evidence.

The checks assume authentic sources, toolchain, imports and build artifacts.
The [dependency audit](totality.md#trust-boundary) also relies on Lean's
environment and traversal APIs. Native execution trusts the compiler,
runtime, platform and optimized standard-library implementations, including
primitive byte arrays. The proofs cover Lean definitions. They do not
certify generated machine code or guarantee enough stack, memory or time
on a particular host.
