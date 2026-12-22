# Decoder API for PDF consumers

The library is pure Lean 4 (`leanprover/lean4:v4.36.0`, no Lake dependencies). Consumers
pin it by full Git revision and set `libraryOnly`, which omits the `Tests`, `Bench` and
`Fuzz` globs and the executables, so the consumer can declare its own `Tests.*` modules
(Plan.md §9). Run `lake update jbig2` and commit the generated manifest with the
declaration. The revision below was tested in an independent package with its own
`Tests.Main` module.

```lean
require jbig2 from git
  "https://github.com/Beneficial-AI-Foundation/lean-jbig2.git" @ "69cac37203739b3937cbd3c89fb98b2dd1d6cae7"
  with NameMap.empty.insert `libraryOnly "true"
```

`import JBIG2.Image` provides `decodeEmbedded`, `decodeFile`, `DecodeOptions`,
`Page` and its accessors, the PDF helpers, `Limits` and `Error`. Use
`import JBIG2` to include the parallel, strict-first and recovery entry
points described below. The independent consumer decoded the three
Annex H pages identically through all four file entry points. LeanPDF's
original integration uses the earlier `4466c7e` pin.

```lean
import JBIG2.Image

/-- A `/JBIG2Decode` image XObject → (width, height, 1-bit DeviceGray rows). -/
def jbig2Image (limits : JBIG2.Limits) (globals : Option ByteArray) (data : ByteArray)
    (width height : Nat) (decodeInverted : Bool) :
    Except JBIG2.Error (Nat × Nat × ByteArray) := do
  let page ← JBIG2.decodeEmbedded limits globals data
  page.checkDims width height
  return (page.width, page.height, page.toPdfSamples decodeInverted)
```

`data` is the image stream after any filters in front of `/JBIG2Decode` have run.
`globals` is the decoded `/JBIG2Globals` stream from `/DecodeParms`, or `none` when there
is none. PDF requires the producer to put **all page-zero segments** in this
separate stream, even when only one image uses them. Several images can share it.
The decoder only reads the bytes, so callers can reuse the same `ByteArray`.

The image XObject carries the segments of one page. PDF recommends page number 1
and forbids the JBIG2 file header, end-of-page (EOP) and end-of-file (EOF)
segments. These are producer requirements under ISO 32000-1 §7.4.7 and Table 12.
Both decoder presets tolerate page-zero segments in the image stream and EOP
or EOF segments that otherwise pass validation. Both reject a nonzero page
association in the globals buffer. See the [file audit](audit/file.md#embedded-order-and-pdf-contract).

## Entry points

```lean
def JBIG2.decodeEmbedded (L : Limits) (globals : Option ByteArray) (data : ByteArray)
    (opt : DecodeOptions := {}) : Except Error Page
def JBIG2.decodeFileParallel (L : Limits) (bytes : ByteArray)
    (opt : DecodeOptions := {}) : Except Error (Array Page)
def JBIG2.decodeFile (L : Limits) (bytes : ByteArray)
    (opt : DecodeOptions := {}) : Except Error (Array Page)
```

* **`decodeEmbedded`** decodes the embedded organisation (T.88 Annex D.3) that PDF uses
  (ISO 32000-1 §7.4.7). It parses the globals buffer first, then the image buffer.
  Before validation it orders all segments from both buffers together by segment
  number. References, retention, page selection and painting follow that order.
  Duplicate numbers are invalid. A dictionary may be stored after a segment
  that refers to it if the dictionary has a lower number.
  * The decoder accepts any nonzero page number. With default page selection,
    a stream with no page fails with `malformed`, stage `decode`, `b = 1`.
  * With the default page selection, several pages fail under strict options with
    `b = 2` (`a` is the page count). With `firstPage` (part of `lenient`) the page
    whose page information segment has the lowest segment number is returned.
  * `pages := .only n` picks page `n`. If the stream lacks it, `b = 3`.
* **`decodeFile`** decodes a JBIG2 file in the sequential or random-access organisation
  (Annex D.1, D.2). It returns the pages in the order of their page information
  segments. Set `pages := .only n` to decode just page `n` (`b = 3` if missing).
  The decoder skips the payloads of unselected pages.
  Both standalone organisations require increasing segment numbers in header order.
  Use this entry point for standalone files. `decodeEmbedded` never switches
  automatically to file decoding or strips a file header.
* **`decodeFileParallel`** (import `JBIG2.Parallel`) returns exactly the same pages or first error as
  `decodeFile` for every input, limit and option (theorem
  [`decodeFileParallel_eq`](../JBIG2Spec/ParallelEquiv.lean)). It can run two
  immediate generic regions on distinct pages concurrently when adjacent or
  separated by an end-of-page and a page-information segment. Other layouts
  use the serial path. Reference release and page updates stay in stream order.
  At most one extra worker decodes ahead. Its known-length region must fit
  the remaining decoded and retained byte budgets at launch and its packed
  bitmap cannot exceed 8 MiB. Allow for that temporary bitmap and a second
  decoder's scratch space in addition to the serial working set.

## Options (`DecodeOptions`)

| Field | Default (`strict`) | `lenient` | Effect |
|---|---|---|---|
| `graph.eofPage` | `true` | `true` | Accept an end-of-file segment with a page association. |
| `graph.deadRefs` | `false` | `true` | Accept references to segments whose retention ended (7.2.4). |
| `lenientOp` | `false` | `true` | Combine a region with its own operator even when the page forbids overriding (jbig2dec). |
| `lenientRefine` | `false` | `true` | Skip the operator and geometry rules of 7.4.7.5 for refinements. |
| `firstPage` | `false` | `true` | Select the first embedded page in segment-number order when `pages = .all`. |
| `pages` | `.all` | `.all` | Page selection: `.all` or `.only n`. |

Pass `{}` or `DecodeOptions.strict` for the strict decoder and `DecodeOptions.lenient` for
the most permissive one. Fields can also be set individually, as in
`{ DecodeOptions.lenient with pages := .only 2 }`. Both presets use the same
segment order. With `graph.deadRefs`, the decoder can retain more data and reach
a resource limit earlier. See the [PDF corpus decisions](deviations-from-spec.md#2-embedded-pdf-streams-task-74-2026-12-16).

### Preserving strict successes

Import `JBIG2.Lenient` for `decodeFileLenient L bytes pages` and
`decodeEmbeddedLenient L globals data pages`. The final argument defaults
to `.all`. Both functions try strict decoding first. A strict success is
returned unchanged, including metadata and padding. Only an error triggers
a fresh attempt with the tolerant preset, the same limits and the same
page selection. The result of that attempt, including any error, is final.
Budget for up to two attempts. These functions preserve the refusal of
legacy encodings.

The [conservativity theorems](../JBIG2Spec/Lenient.lean) apply to these
strict-first entry points. The raw preset still directly enables the
tolerances in the table above.

### Recovering independent regions

Import `JBIG2.Recovery` for `decodeFileRecovering L bytes pages` or
`decodeEmbeddedRecovering L globals data pages`. Selection defaults to
`.all`. A successful call returns a `Recovered` record. Its `value` is the
array of pages or single embedded page. Inspect `issues` before displaying it.
An empty array means no payload was skipped. Each entry identifies the
segment, page (zero for globals), source buffer and original error.
The report has at most `L.maxSegments` entries.

These calls apply strict rules in one pass. For a malformed or truncated
known-length region, pattern dictionary, table or non-aggregation symbol
dictionary with a readable header, the decoder can continue at the next
validated segment. It leaves earlier painting and unpainted default pixels
intact. A skipped dictionary publishes no symbols. Dependent payloads can
therefore generate further issues in stream order.

Framing, graph and page-control errors, unknown lengths on failed payloads,
unsupported features, resource limits and failed refinement-aggregation
dictionaries remain fatal. A fatal error returns no partial page. Choose
this API only when your application can show an incomplete image and
communicate the missing content to its users.

## `Page`

| Accessor | Meaning |
|---|---|
| `width`, `height` | Pixels. The height of a striped page of unknown height is its final height. |
| `stride` | `⌈width / 8⌉` bytes per row. |
| `rows : ByteArray` | `height` rows of `stride` bytes, top row first, **MSB first, 1 = black**, every padding bit **0**. This is a PBM P4 raster without its header. |
| `get x y : Bool` | One pixel (`true` = black; `false` outside the page). |
| `xRes`, `yRes` | Resolution from the page information segment, in **pixels per metre**; 0 = unknown. Real streams often carry 0 or garbage. |
| `defaultPixel` | The page's default pixel value (7.4.8.5). |
| `number` | Page number (page association). |
| `info`, `bitmap` | Raw page information segment and bitmap. The padding bits of `bitmap.data` are not defined; use `rows` or `bitmap.pbm`. |

jbig2dec's `--hash` and `-t pbm` output set the padding bits to the default pixel. To
reproduce them, use `page.bitmap.pbm page.defaultPixel`.

## The PDF sample convention

JBIG2 codes black as 1. Under the default `/Decode [0 1]`, a 1-bit PDF DeviceGray sample
of 0 is black. ISO 32000-1 §7.4.7 does not say which way the filter's output goes. PDF
readers invert the decoded bits so that JBIG2 black shows as black.
`page.toPdfSamples decodeInverted` returns the 1-bit DeviceGray values to paint, with the
image dictionary's `/Decode` already applied. The layout is the same as `rows`.

* With `decodeInverted := false` (no `/Decode`, or `[0 1]`), each value is 1 − pixel, so
  0 = black. This is the filter's output.
* With `decodeInverted := true` (`/Decode [1 0]`), each value is the pixel itself
  (`= rows`), so the image appears inverted.

**`/ImageMask true`.** A stencil mask paints the current colour where its sample is 0
under `/Decode [0 1]` and where its sample is 1 under `[1 0]`. Either way, the painted
pixels are the **0 bits of `toPdfSamples decodeInverted`**. With the default `/Decode`
these are the JBIG2 black pixels. The consumer composes the mask.

If the consumer already applies `/Decode`, pass `false` here. Applying the inversion
twice silently reverses the intended polarity. Verify this at the rendered placement,
including stencil paint, when integrating a new reader.

## Dimensions

The page comes from the stream's page information segment, not from the image dictionary.
Re-validate it against the dictionary with `page.checkDims width height`. A width mismatch
fails with `malformed`, stage `decode`, `a` = the page width, `b = 4`. A height mismatch
fails with `a` = the page height, `b = 5`. For example, pdfium's `bug_674771` declares
400×400 for a 3562×851 page. The example above
checks dimensions after decoding, so allocation has already happened within `Limits`.

For a strict PDF consumer, preflight the page before allocating its bitmap.
Use `parseEmbedded` with the two buffers, apply `ParsedFile.orderEmbedded`,
`validate` with the same graph options, and select with `embeddedPage`. Read the
selected page information segment through `Input.dataReader` and `parsePageInfo`.
Require the declared width and known height to match the dictionary. For an unknown
striped height, enforce the decoded-byte cap during growth and check the final
height. Keep the final `checkDims` in either case. Packed rows require
`((width + 7) / 8) * height` bytes with integer division. Bound the consumer's
expanded samples and rendering buffers separately.

## Limits

`JBIG2.Limits` controls dimensions, counts, packed storage and work.
`Limits.default` is generous. `Limits.tight` suits fuzzing. A
`limitExceeded k` error reports the requested value in `a` and the
applicable bound in `b`.

### Page and storage budgets

* `maxPageSide` and `maxPageArea` bound page and region dimensions and area.
* `maxDecodedBytes` covers emitted pages plus all open page buffers.
  Each raster costs `ceil(width / 8) × height` bytes. A known-height page
  starts at full size. An unknown-height page starts at zero rows and
  grows during region placement or at an end-of-stripe marker.
* `maxRetainedBytes` covers **all open page buffers together** plus
  intermediate bitmaps, pattern bitmaps, exported symbols and retained
  dictionary contexts. Re-exported symbols may be charged more than once.
  Code tables have separate line and segment limits. Emitting a page
  removes its buffer and releases its page-local results.

Before storing a result, the decoder checks the retained total including
that result and the current buffers. At each continued segment boundary
it checks again after applying the reference retention bits. This second
check catches newly opened or grown pages. A refusal reports
`limitExceeded .retainedBytes` at stage `page`, with the offset of the
segment's first data byte. These limits concern logical storage between
segments. Temporary decoding allocations and runtime overhead can make
peak memory higher.

For example, a text segment grows a page to 12 × 6 pixels (12 bytes)
using a six-byte dictionary. If it releases the dictionary, the strict
decoder succeeds with a 12-byte retained budget. Keeping the reference
requires 18 bytes. With `graph.deadRefs` enabled, including in the lenient
preset, the decoder skips this release and also requires 18 bytes.
See `retainedChecks` in [Tests/Decode.lean](../Tests/Decode.lean).

### Work and count budgets

At segment dispatch, `decodeFile` and `decodeEmbedded` set the stage work
limit to `min(maxWork, workBase + workPerByte × segmentDataBytes)`.
Defaults are 2³⁴, 2²⁵ and 8,192 respectively. The base accommodates
small, highly compressed inputs. Only the current segment's data counts,
so unrelated pages and globals cannot increase its allowance. Direct
stage callers can use `Limits.forSegment` themselves. Current work checks
count new symbol pixels in a dictionary and halftone work.

Both presets also apply two fixed per-dictionary limits in Huffman and
arithmetic coding. Let `n` be the number of new symbols and `t` the
number of input symbols plus `n`.

| Operation | Limit | When checked |
|---|---|---|
| Empty height classes | `n + 1024` | After the class, including any collective bitmap data |
| Export flag runs, including zero-length runs | `2 × t + 2 + 1024` | Before reading another run |

Exceeding either count reports `limitExceeded .work` at stage
`symbolDict` with the requested count and the corresponding table
bound. Even a conforming stream can hit these limits. Increasing
`maxWork` leaves them unchanged. See the [dictionary audit](audit/symbol.md#resource-policy).
Work limits do not set a wall-clock deadline or cumulative document budget.

The other count and size limits are `maxPages`, `maxSegments`,
`maxReferredSegments`, `maxSymbolsPerDict`, `maxSymbolsTotal`,
`maxSymbolSide`, `maxTextInstances`, `maxPatterns`, `maxGridCells`
and `maxHuffmanLines`.

## Errors

`JBIG2.Error` is plain data with no text (Plan.md §3 rule 6). It carries:

* `kind`: `truncated`, `malformed`, `unsupported` or `limitExceeded k`;
* `stage`: `decode`, `file`, `segment`, `segmentGraph`, `mq`, `intDecode`, `huffman`,
  `mmr`, `generic`, `refine`, `symbolDict`, `text`, `patternDict`, `halftone` or `page`;
* `offset`: a byte offset;
* `a`, `b`: two stage-specific numbers.

For embedded segment errors the offset is relative to the original globals or
image buffer, even after reordering. The error alone does not identify the buffer.
The decoder returns `unsupported` for the colour palette segment (54, the T.88
colour extension, which PDF cannot carry) or an unknown extension segment marked
necessary. Keep the typed result until the renderer decides how to report the
failure. The caller formats diagnostic text.

## Guarantees

* `decodeEmbedded` and `decodeFile` are total, with no `IO`, `partial` or `unsafe`. Their
  axioms are `propext`, `Classical.choice` and `Quot.sound` (`#print axioms`).
* `Page.checkDims_ok_iff` states that `checkDims` succeeds exactly when both dimensions
  agree.
* For the end-to-end equivalence of each stage with the executable specification, see
  Plan.md §4 and `progress.md`.
