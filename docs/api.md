# Decoder API for PDF consumers

The library is pure Lean 4 (`leanprover/lean4:v4.36.0`, no Lake dependencies). Consumers
pin it by full Git revision and set `libraryOnly`, which omits the `Tests`, `Bench` and
`Fuzz` globs and the executables, so the consumer can declare its own `Tests.*` modules
(Plan.md §9). Run `lake update jbig2` and commit the generated manifest with the
declaration.

```lean
require jbig2 from git
  "https://github.com/Beneficial-AI-Foundation/lean-jbig2.git" @ "<full commit>"
  with NameMap.empty.insert `libraryOnly "true"
```

`import JBIG2.Image` brings in the whole consumer API. It covers `decodeEmbedded`,
`decodeFile`, `DecodeOptions`, `Page` and its accessors, the PDF helpers, `Limits` and
`Error`.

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
is none. One globals stream may be shared by several images. The decoder only reads it, so
pass the same `ByteArray` each time.

## Entry points

```lean
def JBIG2.decodeEmbedded (L : Limits) (globals : Option ByteArray) (data : ByteArray)
    (opt : DecodeOptions := {}) : Except Error Page
def JBIG2.decodeFile (L : Limits) (bytes : ByteArray)
    (opt : DecodeOptions := {}) : Except Error (Array Page)
```

* **`decodeEmbedded`** decodes the embedded organisation (T.88 Annex D.3) that PDF uses
  (ISO 32000-1 §7.4.7). The stream has no file header and needs no end-of-page or
  end-of-file segments, though either may appear. The globals' segments are read first.
  The stream must hold exactly **one page**. Its page number may be anything; PDF says
  only that it "should be" 1.
  * A stream with no page fails with `malformed`, stage `decode`, `b = 1`.
  * A stream with several pages fails under the strict options with `b = 2` (`a` = the
    number of pages). With `firstPage` (part of `lenient`) the first page is returned.
  * `pages := .only n` picks page `n`. If the stream lacks it: `b = 3`.
* **`decodeFile`** decodes a JBIG2 file in the sequential or random-access organisation
  (Annex D.1, D.2). It returns the pages in the order of their page information
  segments: all of them, or only page `n` with `pages := .only n` (`b = 3` if missing). Segments of pages that are not selected
  are skipped and not decoded.
* A stream that wrongly starts with a JBIG2 file header is currently refused by
  `decodeEmbedded`. `decodeFile` decodes such bytes. Task 7.4 decides the tolerance.

## Options (`DecodeOptions`)

| Field | Default (`strict`) | `lenient` | Effect |
|---|---|---|---|
| `graph.eofPage` | `true` | `true` | Accept an end-of-file segment with a page association. |
| `graph.deadRefs` | `false` | `true` | Accept references to segments whose retention ended (7.2.4). |
| `lenientOp` | `false` | `true` | Combine a region with its own operator even when the page forbids overriding (jbig2dec). |
| `lenientRefine` | `false` | `true` | Skip the operator and geometry rules of 7.4.7.5 for refinements. |
| `firstPage` | `false` | `true` | Embedded stream with several pages: return the first. |
| `pages` | `.all` | `.all` | Page selection: `.all` or `.only n`. |

Pass `{}` or `DecodeOptions.strict` for the strict decoder and `DecodeOptions.lenient` for
the most permissive one. Fields can also be set individually, as in
`{ DecodeOptions.lenient with pages := .only 2 }`. Lenient options only turn an error into
a decode. A stream that decodes under the strict options gives the same page under the
lenient ones; this has not been proved. Which tolerances real PDFs need is decided from
the PDF corpus (tasks 7.3, 7.4, `docs/deviations-from-spec.md`).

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

Plan.md §10 (M7) leaves this convention open until it is confirmed against two readers.

## Dimensions

The page comes from the stream's page information segment, not from the image dictionary.
Re-validate it against the dictionary with `page.checkDims width height`. A width mismatch
fails with `malformed`, stage `decode`, `a` = the page width, `b = 4`. A height mismatch
fails with `a` = the page height, `b = 5`. For example, pdfium's `bug_674771` declares
400×400 for a 3562×851 page. Whether to reject, crop or pad is the consumer's choice. The
page has already been allocated within `Limits` by then. To refuse an oversized stream
before decoding, derive the limits from the dictionary, e.g. `maxPageSide`, `maxPageArea`
and `maxDecodedBytes` from `/Width × /Height`.

## Limits

`JBIG2.Limits` (`JBIG2/Limits.lean`) bounds every size and count a stream declares. Each
bound is checked before allocating. `Limits.default` is generous; `Limits.tight` suits
fuzzing. The fields a PDF consumer maps its own budgets onto are:

* `maxPageSide` and `maxPageArea` bound the page and every region bitmap.
* `maxDecodedBytes` bounds the packed bytes of all emitted pages. One page is
  `stride × height`.
* `maxRetainedBytes` bounds bitmaps and dictionaries kept between segments, plus the open
  page.
* At segment dispatch, `decodeFile` and `decodeEmbedded` set the stage work limit to
  `min(maxWork, workBase + workPerByte × segmentDataBytes)`. Defaults are 2³⁴,
  2²⁵ and 8,192 respectively. The base accommodates small, highly compressed inputs.
  Only the current segment's data counts, so unrelated pages and globals cannot
  increase its allowance. Direct stage callers can use `Limits.forSegment` themselves.
  Current work checks count new symbol pixels in a dictionary and halftone work.
  A refusal reports `limitExceeded .work` with the effective bound in `b`.
  These checks do not impose a wall-clock deadline or a cumulative document budget.

The remaining fields bound counts: `maxPages`, `maxSegments`, `maxReferredSegments`,
`maxSymbolsPerDict`, `maxSymbolsTotal`, `maxSymbolSide`, `maxTextInstances`,
`maxPatterns`, `maxGridCells` and `maxHuffmanLines`. When a bound is exceeded the error
kind is `limitExceeded k`, where `k` names the field, `a` is the requested value and `b`
is the bound.

## Errors

`JBIG2.Error` is plain data with no text (Plan.md §3 rule 6). It carries:

* `kind`: `truncated`, `malformed`, `unsupported` or `limitExceeded k`;
* `stage`: `decode`, `file`, `segment`, `segmentGraph`, `mq`, `intDecode`, `huffman`,
  `mmr`, `generic`, `refine`, `symbolDict`, `text`, `patternDict`, `halftone` or `page`;
* `offset`: a byte offset;
* `a`, `b`: two stage-specific numbers.

For an embedded stream the offset points into the buffer the failing segment came from,
either the globals or the image stream. `unsupported` marks what the decoder leaves out:
the colour palette segment (54, the T.88 colour extension, which PDF cannot carry), an
extension segment marked necessary that the decoder does not know. (Since task 7.2 the
segments of several pages may interleave in a file; `decodeFile` returns the pages in the
order of their page information segments.) Keep the typed result until the renderer
decides how to report the failure; rendering text is the caller's job.

## Guarantees

* `decodeEmbedded` and `decodeFile` are total, with no `IO`, `partial` or `unsafe`. Their
  axioms are `propext`, `Classical.choice` and `Quot.sound` (`#print axioms`).
* `Page.checkDims_ok_iff` states that `checkDims` succeeds exactly when both dimensions
  agree.
* For the end-to-end equivalence of each stage with the executable specification, see
  Plan.md §4 and `progress.md`.
