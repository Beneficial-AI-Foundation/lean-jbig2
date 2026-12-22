# Performance baseline and targets; reference decoders

## Purpose

Plan.md section 6 sets the speed target: on the benchmark set (Plan section 8.6; the
`benchmark` block of `corpus/manifest.json`, see `docs/corpus.md`), single-threaded decode
within **2x** of jbig2dec. This file turns that into numbers: the jbig2dec 0.20 baseline
below and, per file, a budget of 2x its median (column "Target ms"). Milestone M10 is judged
against these numbers. The second part of this file records the reference decoders (oracles)
used by the differential tests and the choice of the second oracle (Plan section 10).

## Machine

* aarch64, Linux 7.0.14 sandbox (Debian 13 trixie userland), 8 cores (`os.cpu_count()` = 8),
  CPU vendor Apple, model name not exposed by the VM.
* `jbig2dec 0.20` (Debian package `jbig2dec`); jbig2dec is single-threaded.
* Measured 2026-12-16 00:33 UTC. Other agents shared the machine (load average about 2 of 8
  cores); a second run with 5 runs per file gave medians within 0.2 ms (below 50 ms) and
  within 2 ms (the two 600 dpi pages) of the table below.

## Command

```
scripts/bench-jbig2dec.sh             # Markdown table, median of 5 runs (+1 warm-up) per file
scripts/bench-jbig2dec.sh --runs 9    # the numbers below
scripts/bench-jbig2dec.sh --csv       # CSV
```

For each file: one warm-up run, then N runs of `jbig2dec -q -t pbm -o OUT FILE`; the value is
the median wall time of the whole process (start, parse, decode, PBM write to a temporary
directory), measured with `time.perf_counter_ns`. The first row times `jbig2dec --version`,
the fixed cost of starting the process. Mpx is the sum of width x height over the decoded
pages. The script exits 0 with a message if `jbig2dec` is not installed; the file list
comes from the manifest. Run it on a quiet machine to refresh the numbers.

## Baseline (jbig2dec 0.20, wall time in ms, 9 runs)

| file | bytes | pages | page size | Mpx | median ms | min ms | Mpx/s | note |
|---|---|---|---|---|---|---|---|---|
| (process start) | - | - | - | - | 0.3 | 0.3 | - |  |
| annex-h.jbig2 | 860 | 3 | 37x8 64x56 | 0.01 | 0.6 | 0.5 | 14 |  |
| 042_1.jb2 | 46321 | 1 | 1728x2339 | 4.04 | 13.5 | 13.4 | 299 |  |
| 042_10.jb2 | 47551 | 1 | 1728x2339 | 4.04 | 6.7 | 6.5 | 604 |  |
| 042_11.jb2 | 72618 | 1 | 1728x2339 | 4.04 | 4.3 | 4.2 | 943 |  |
| 042_22.jb2 | 38984 | 1 | 1728x2339 | 4.04 | 45.6 | 45.5 | 89 |  |
| 042_3.jb2 | 64265 | 1 | 1728x2339 | 4.04 | 3.9 | 3.8 | 1047 |  |
| 042_9.jb2 | 50803 | 1 | 1728x2339 | 4.04 | 14.0 | 13.7 | 289 |  |
| amb_1.jb2 | 16421 | 1 | 800x1200 | 0.96 | 2.6 | 2.5 | 372 |  |
| amb_2.jb2 | 28680 | 1 | 800x1200 | 0.96 | 2.0 | 2.0 | 484 |  |
| 200-4-0-stripe.jb2 | 46326 | 1 | 1700x2200 | 3.74 | 14.4 | 14.3 | 259 |  |
| 200-lossless.jb2 | 139021 | 1 | 1700x2200 | 3.74 | 19.1 | 18.9 | 196 |  |
| 600-6-45.jb2 | 198343 | 1 | 5100x6600 | 33.66 | 140.8 | 140.0 | 239 |  |
| 600-lossless.jb2 | 1156563 | 1 | 5100x6600 | 33.66 | 164.2 | 162.1 | 205 |  |

## Derived targets (Plan section 6: within 2x of jbig2dec, single-threaded)

The budget is 2x the median above, measured the same way (whole process, decode to PBM).
The total is the sum over the 13 benchmark streams. If our timing excludes process start
and output (a decode-only loop inside one process), compare against the same measurement of
jbig2dec, not against this table.

| file | what it exercises | jbig2dec ms | Target ms (2x) |
|---|---|---|---|
| annex-h.jbig2 | 3 pages: symbols/text, halftone, generic | 0.6 | 1.2 |
| 042_1.jb2 | generic, MQ, template 0 | 13.5 | 27 |
| 042_10.jb2 | symbol dictionary + text, MQ | 6.7 | 13.4 |
| 042_11.jb2 | symbol dictionary + text, Huffman | 4.3 | 8.6 |
| 042_22.jb2 | text with refinement, RTEMPLATE 1 | 45.6 | 91 |
| 042_3.jb2 | generic, MMR | 3.9 | 7.8 |
| 042_9.jb2 | generic, MQ, striped, unknown height | 14.0 | 28 |
| amb_1.jb2 | halftone, MQ | 2.6 | 5.2 |
| amb_2.jb2 | halftone, MMR | 2.0 | 4.0 |
| 200-4-0-stripe.jb2 | halftone 200 dpi, striped | 14.4 | 29 |
| 200-lossless.jb2 | generic 200 dpi letter page | 19.1 | 38 |
| 600-6-45.jb2 | halftone 600 dpi, 33.7 Mpx | 140.8 | 282 |
| 600-lossless.jb2 | generic 600 dpi letter page, 33.7 Mpx | 164.2 | 328 |
| **total (13 file-format streams)** | | **431.7** | **863** |

PDF-embedded streams (task 0.8; `jbig2dec -e [globals] stream`, 5 runs, same machine, measured
by the orchestrator in wave 3 after the benchmark script learned the `embedded` entries):

| file | what it exercises | jbig2dec ms | Target ms (2x) |
|---|---|---|---|
| obj209.jb2e (pdf.js issue12963) | scanned A4 at 300 dpi, 2480x3506 | 23.9 | 48 |
| obj9.jb2e (OCRmyPDF) | 2550x3300, with /JBIG2Globals | 6.0 | 12 |
| obj7.jb2e (OCRmyPDF) | 2550x3300, with /JBIG2Globals | 26.4 | 53 |
| obj17.jb2e (pikepdf jbig2global) | 4000x2864, with /JBIG2Globals | 9.8 | 20 |
| **total (all 17)** | | **497.8** | **996** |

Observations: jbig2dec decodes generic MQ pages at roughly 200-300 Mpx/s; MMR and Huffman
text pages are cheaper, generic refinement (`042_22`, about 89 Mpx/s) is the slowest path per
pixel. Process start is 0.3 ms, so `annex-h.jbig2` (0.6 ms) measures start-up, not decoding:
its target is met only if our executable also starts in well under a millisecond.

The PDF corpus (task 0.8) filled the two gaps of the first set (a 300 dpi page; streams with
separate `/JBIG2Globals`); the table above includes them.

## Reference decoders (oracles) — `scripts/decode-ref.py`

`python3 -I scripts/decode-ref.py FILE` (annex-D file), `-e STREAM [--globals G]` (PDF
embedded stream) or `--pdf PDF`; `--oracle jbig2dec|poppler|hayro|all`, `-o DIR` writes
`DIR/<oracle>/page-NNN.pbm`, `--hash` prints a jbig2dec-compatible SHA-1 per oracle, and a
JSON summary records tool versions, per-oracle status, page sizes and page hashes and whether
the oracles agree. A missing tool gives status `skipped` (exit 0).

* **jbig2dec** (Artifex) — the primary oracle.
* **poppler `pdfimages`** (xpdf lineage, independent of jbig2dec) — **the second oracle
  chosen at M0** (Plan section 10 open question). It is a Debian/Ubuntu/Homebrew package
  (`poppler-utils` / `poppler`), so CI installs it like jbig2dec. It reads only PDFs, so
  `decode-ref.py` wraps the stream into a minimal PDF itself: an annex-D file is converted to
  embedded form (file header, end-of-page and end-of-file segments dropped; page-0 segments
  become `/JBIG2Globals`; one image per page; random-access files re-interleaved; unknown
  data lengths resolved by scanning for the end marker; unknown page height from the
  end-of-stripe rows). `pdfimages` writes PBM with 1 = black, matching jbig2dec.
* **hayro-jbig2** (Rust, independent lineage) — supported when a CLI named `hayro-jbig2`
  (or `$DECODE_REF_HAYRO`) is on PATH, with the contract
  `hayro-jbig2 [--embedded] [--globals G] INPUT OUT.pbm` (concatenated P4 pages, 1 = black)
  and `--version`. The crate ships no CLI and the sandbox has no Rust toolchain (crates.io
  is not reachable), so it is not used yet. It is the only oracle for the extended template
  (jbig2dec refuses it; poppler ignores the flag and its output there is unverified), so a
  thin CLI over the crate is needed by Phase 3's extended-template work.
* PDFium through pdf.js is the same lineage as PDFium and not used.

Validation on 2026-12-16 against the 67 decoded-document checksums of jbig2dec's
`test_jbig2dec.py` (manifest group `jbig2dec-checksums`):

* jbig2dec via `decode-ref.py FILE`: **67/67** document hashes equal the published
  checksums (the hash computed from the split PBM pages also equals jbig2dec's own `--hash`
  every time). `042_13` and `042_14` are reported as status `failed`: jbig2dec prints a
  FATAL ERROR (and exits 0) and its published checksum is the white page.
* The file-to-embedded conversion: each file converted to globals + page streams and decoded
  with `decode-ref.py -e STREAM --globals G` by jbig2dec: **67/67** equal.
* poppler 25.03.0: **27/67** document hashes equal jbig2dec's: 23 of the 25 `042_*`
  (including the white page of `042_13`/`042_14`, where poppler also reports
  symbol-dictionary syntax errors), both
  `amb_*`, `200-lossless` and `600-lossless`. It disagrees on
  * `042_3` (generic region, MMR: 6875 pixels in 311 rows differ) and `042_24` (refinement
    region), silently. All `042_*` encode the same page `042.bmp`, and the base bitmaps
    hash to the published values (`042.bmp` to `known_042_DECODED`, `amb.bmp` to
    `known_amb_DECODED`; checked 2026-12-16), so poppler is wrong there;
  * 35 of the 38 T.89 halftone streams, where it reports `Bad pattern bitmap` (the
    non-striped ones then decode to an all-white page; 10 striped ones also report
    `extraneous bytes after segment`);
  * `600-20-0`, `600-30-0`, `600-30-45` (halftone, 5100x6600), silently, with millions of
    pixels different. The T.89 checksums are jbig2dec's own regression values, not an
    independent reference, so these three are unresolved until our decoder or hayro-jbig2
    gives a third opinion.

  jbig2dec decodes the identical embedded streams to the published checksums, so the
  disagreements are not caused by the PDF wrapper. Consequence: poppler confirms generic MQ,
  symbol/text and small MQ/MMR halftone pages; on MMR generic regions, refinement regions
  and the T.89 halftones it is no oracle, and disagreements there are triaged against
  jbig2dec and the published reference bitmaps (task 7.4).

The converse also occurs: on hayro-jbig2's `generic_unknown_length_custom_at.jbig2` (a
generic region of unknown data length whose adaptive-template bytes contain `FF AC`, the
end marker) jbig2dec 0.20 stops with `segment contains more rows than stated in header`,
while poppler's page equals that of `generic_unknown_length.jbig2` (hayro expects the same
reference image, `truchet`, for both). The end-marker scan must start after the AT bytes.

## MQ and integer decoder throughput (task 2.9, `lake exe bench-mq`)

Median of 5 runs, same machine as above (aarch64, 8 cores), 2026-12-16; MB = 10⁶ input bytes.
On random bytes the decoder drifts into deep MPS states (about 58 decisions per byte with one
context), so decisions/s is the meaningful figure there; the encoder-stream rows give realistic MB/s.

| decoder, data | contexts | decisions | bytes | ms | M dec/s | MB/s |
|---|---|---|---|---|---|---|
| fast MQ, random bytes, one context | 1 | 116425925 | 2000000 | 593.4 | 196.2 | 3.4 |
| fast MQ, random bytes, last 9 decisions pick the context | 512 | 84676272 | 2000000 | 597.0 | 141.8 | 3.4 |
| fast MQ, random bytes, last 16 decisions pick the context | 65536 | 22597097 | 2000000 | 281.0 | 80.4 | 7.1 |
| fast MQ, encoder stream, p(LPS) 0.02 | 16 | 2000000 | 36486 | 14.0 | 142.7 | 2.6 |
| fast MQ, encoder stream, p(LPS) 0.1 | 16 | 2000000 | 123954 | 19.0 | 105.5 | 6.5 |
| fast MQ, encoder stream, p(LPS) 0.5 | 16 | 2000000 | 262373 | 27.4 | 72.9 | 9.6 |
| spec `Spec.MQ.decodeFresh`, one segment | 1 | 29698 | 3000 | 11.1 | 2.7 | 0.3 |
| fast list API `MQ.decodeFresh`, same segment | 1 | 29698 | 3000 | 0.4 | 67.9 | 6.9 |

Integer decoders (integers / OOB / decisions / bytes / ms → M integers/s, M decisions/s, MB/s):

| decoder, data | integers | OOB | decisions | bytes | ms | M int/s | M dec/s | MB/s |
|---|---|---|---|---|---|---|---|---|
| `IAx`, random data | 6817817 | 83750 | 71870512 | 2000000 | 767.1 | 8.9 | 93.7 | 2.6 |
| `IAx`, encoder stream of small values | 100000 | 1559 | 793623 | 67370 | 8.5 | 11.7 | 93.0 | 7.9 |
| `IAID`, code length 8 | 8544409 | 0 | 68355272 | 2000000 | 510.8 | 16.7 | 133.8 | 3.9 |
| `IAID`, code length 16 | 3444191 | 0 | 55107056 | 2000000 | 542.6 | 6.3 | 101.6 | 3.7 |

M2 round trips: `JBIG2_MQ_ROUNDTRIPS=1000000 lake exe tests` → `mq round trips: 1000000/1000000 ok
(72244565 decisions, 9538844 coded bytes, 124453 ms)` through the spec and the fast decoder.

## Production decoder at the start of Phase 10

Build with `lake build bench`, then run `scripts/bench.sh --runs 7 --json results.json`.
Add `--check` to require all 17 single-thread medians to meet the 2× bound.
The driver compares fresh whole-process PBM timings on the same machine,
alternates the order of the decoders, and checks every visible pixel of
every page outside the timer. Stage timings come from a separate warm-up.
Only `200-4-0-stripe.jb2` needs the expired-reference option. The decoder
uses the default limits throughout.

### Initial run at 0317406

2026-12-22T16:28:29.405546+00:00 · Linux-7.0.14-sailor.8-arm64-16k-aarch64-with-glibc2.41 · jbig2dec 0.20 · leanprover/lean4:v4.36.0

Single-thread process medians over 7 runs. Stage times from the separate Lean warm-up. All times in ms.

| input | jbig2dec | Lean | ratio | ≤2× | parse | validate | decode | output |
|---|---:|---:|---:|---|---:|---:|---:|---:|
| annex-h.jbig2 | 0.705 | 1.876 | 2.66× | no | 0.013 | 0.018 | 0.346 | 0.047 |
| 042_1.jb2 | 14.691 | 38.579 | 2.63× | no | 0.006 | 0.009 | 37.140 | 0.118 |
| 042_10.jb2 | 7.481 | 24.629 | 3.29× | no | 0.008 | 0.011 | 22.989 | 0.096 |
| 042_11.jb2 | 6.028 | 37.942 | 6.29× | no | 0.007 | 0.010 | 32.648 | 0.091 |
| 042_22.jb2 | 50.394 | 49.681 | 0.99× | yes | 0.009 | 0.012 | 47.481 | 0.094 |
| 042_3.jb2 | 4.762 | 20.798 | 4.37× | no | 0.008 | 0.010 | 18.750 | 0.130 |
| 042_9.jb2 | 14.762 | 38.712 | 2.62× | no | 0.014 | 0.014 | 36.651 | 0.115 |
| amb_1.jb2 | 2.880 | 12.306 | 4.27× | no | 0.007 | 0.010 | 10.363 | 0.063 |
| amb_2.jb2 | 2.213 | 12.009 | 5.43× | no | 0.006 | 0.010 | 10.350 | 0.050 |
| 200-4-0-stripe.jb2 (--dead-refs) | 15.249 | 48.370 | 3.17× | no | 0.011 | 0.014 | 45.949 | 0.131 |
| 200-lossless.jb2 | 20.427 | 45.879 | 2.25× | no | 0.007 | 0.009 | 42.754 | 0.122 |
| 600-6-45.jb2 | 159.334 | 654.579 | 4.11× | no | 0.008 | 0.011 | 611.300 | 0.828 |
| 600-lossless.jb2 | 188.312 | 411.886 | 2.19× | no | 0.007 | 0.009 | 398.401 | 0.867 |
| obj209.jb2e | 27.746 | 85.400 | 3.08× | no | 0.007 | 0.009 | 80.272 | 0.127 |
| obj9.jb2e | 7.799 | 41.008 | 5.26× | no | 0.008 | 0.009 | 32.633 | 0.179 |
| obj7.jb2e | 30.678 | 89.439 | 2.92× | no | 0.007 | 0.019 | 88.478 | 0.203 |
| obj17.jb2e | 12.034 | 50.483 | 4.19× | no | 0.008 | 0.010 | 70.134 | 0.310 |

17/17 validated, 1 within 2×.

### Profiling

`scripts/profile-bench.sh --list` lists inputs. Pass one basename instead of
`--list` to capture a Callgrind instruction profile. These counts do not
measure elapsed time. In the first profiles, MQ step and renormalization
accounted for about 59% of instructions on `042_1.jb2`. Byte composition
alone took 47% on `obj9.jb2e`. On `042_3.jb2`, composition took 28%
and MMR change scanning took 22%. The smaller halftone pages spent over
a third of their instructions in the composition row loop.

### After waves 119 and 120

The same command and timing boundaries as the initial Lean run apply.
The compiled decoder now uses checked word cursors for composition,
a common-case MQ step, byte-based MMR transitions, row-local MQ registers
for unmasked generic regions, specialized pattern placement and bounded
Huffman lookahead. All comparisons check the visible bits of every page.

2026-12-22T17:11:35.090091+00:00 · Linux-7.0.14-sailor.8-arm64-16k-aarch64-with-glibc2.41 · jbig2dec 0.20 · leanprover/lean4:v4.36.0

Single-thread process medians over 7 runs. Stage times from the separate Lean warm-up. All times in ms.

| input | jbig2dec | Lean | ratio | ≤2× | parse | validate | decode | output |
|---|---:|---:|---:|---|---:|---:|---:|---:|
| annex-h.jbig2 | 0.609 | 1.684 | 2.77× | no | 0.011 | 0.017 | 0.284 | 0.025 |
| 042_1.jb2 | 14.372 | 19.285 | 1.34× | yes | 0.006 | 0.008 | 17.304 | 0.109 |
| 042_10.jb2 | 7.075 | 14.489 | 2.05× | no | 0.008 | 0.011 | 13.104 | 0.126 |
| 042_11.jb2 | 4.583 | 12.366 | 2.70× | no | 0.007 | 0.010 | 10.442 | 0.078 |
| 042_22.jb2 | 46.600 | 32.741 | 0.70× | yes | 0.007 | 0.010 | 30.557 | 0.086 |
| 042_3.jb2 | 4.440 | 9.561 | 2.15× | no | 0.007 | 0.009 | 8.132 | 0.097 |
| 042_9.jb2 | 14.872 | 20.674 | 1.39× | yes | 0.013 | 0.016 | 18.176 | 0.085 |
| amb_1.jb2 | 3.310 | 6.104 | 1.84× | yes | 0.007 | 0.011 | 3.882 | 0.055 |
| amb_2.jb2 | 2.444 | 5.817 | 2.38× | no | 0.007 | 0.011 | 4.257 | 0.039 |
| 200-4-0-stripe.jb2 (--dead-refs) | 15.542 | 21.074 | 1.36× | yes | 0.013 | 0.017 | 19.074 | 0.143 |
| 200-lossless.jb2 | 20.985 | 29.437 | 1.40× | yes | 0.010 | 0.010 | 26.959 | 0.114 |
| 600-6-45.jb2 | 147.498 | 298.069 | 2.02× | no | 0.008 | 0.010 | 294.020 | 0.449 |
| 600-lossless.jb2 | 173.267 | 232.364 | 1.34× | yes | 0.008 | 0.009 | 226.494 | 0.880 |
| obj209.jb2e | 24.968 | 31.159 | 1.25× | yes | 0.007 | 0.009 | 30.435 | 0.126 |
| obj9.jb2e | 6.306 | 13.585 | 2.15× | no | 0.007 | 0.009 | 12.543 | 0.176 |
| obj7.jb2e | 27.367 | 35.700 | 1.30× | yes | 0.006 | 0.007 | 33.357 | 0.156 |
| obj17.jb2e | 10.060 | 19.023 | 1.89× | yes | 0.007 | 0.009 | 16.880 | 0.106 |

17/17 validated, 10 within 2×.

Together these medians total 803.13 ms for Lean and 524.30 ms for jbig2dec.
Seven individual misses remain. On the small Annex H input, the measured
Lean stages together account for 0.34 ms of a 1.68 ms process. The decoder
comparison described under Derived targets requires timing both decoders
in process if excluding startup.

Callgrind counts for the next round show where work remains.

* On `042_11` the new collective symbol and Huffman code reduced the
  instruction count from 611 million to 257 million. MMR row decoding
  and painting together now account for 21% of the total.
* On `obj9` byte pushes and repeated fills account for 22% and the
  composition loops for about 20%.
* On `600-6-45` the masked generic row loop takes 30%. Pattern placement
  and construction of the skip mask are also significant.

## Comparing decoder calls

After `lake build bench`, run
`scripts/bench.sh --in-process --runs 21 --json timings.json --check`.
This is the alternative comparison specified under Derived targets. It
requires a C compiler and libjbig2dec 0.20 alongside the CLI. The C worker
runs separately from Lean. Neither the library nor the worker becomes a
Lake dependency.

Both workers load the input before measurement. Each timed sample starts
a fresh decode from bytes, including any globals, parsing, validation and
retrieval of all pages. The clocks stop before formatting or writing PBMs.
Each worker warms up once, then the driver alternates the order of measured
pairs. It checks all 19 decoded pages across the 17 streams against the CLI
for every sample. Stage timings come from a separate process. The 2× check
uses the unrounded ratio of medians for **each** input.

### Whole-process results after wave 123

The command without `--in-process` still includes startup, file I/O and PBM
output. It retains its own per-input `--check`. These numbers show the cost
of launching a decoder separately for each file.

2026-12-22T17:39:19.250804+00:00 · Linux-7.0.14-sailor.8-arm64-16k-aarch64-with-glibc2.41 · jbig2dec 0.20 · leanprover/lean4:v4.36.0

Single-thread process medians over 9 runs. Stage times from the separate Lean warm-up. All times in ms.

| input | jbig2dec | Lean | ratio | ≤2× | parse | validate | decode | output |
|---|---:|---:|---:|---|---:|---:|---:|---:|
| annex-h.jbig2 | 0.590 | 1.622 | 2.75× | no | 0.011 | 0.017 | 0.293 | 0.033 |
| 042_1.jb2 | 14.520 | 17.988 | 1.24× | yes | 0.006 | 0.010 | 17.567 | 0.091 |
| 042_10.jb2 | 7.110 | 12.964 | 1.82× | yes | 0.007 | 0.010 | 11.184 | 0.064 |
| 042_11.jb2 | 4.628 | 9.822 | 2.12× | no | 0.007 | 0.011 | 7.984 | 0.083 |
| 042_22.jb2 | 47.199 | 31.107 | 0.66× | yes | 0.008 | 0.011 | 29.405 | 0.099 |
| 042_3.jb2 | 4.234 | 6.739 | 1.59× | yes | 0.006 | 0.010 | 5.215 | 0.076 |
| 042_9.jb2 | 15.154 | 19.843 | 1.31× | yes | 0.011 | 0.013 | 17.645 | 0.097 |
| amb_1.jb2 | 2.903 | 4.986 | 1.72× | yes | 0.010 | 0.016 | 3.315 | 0.053 |
| amb_2.jb2 | 2.158 | 4.251 | 1.97× | yes | 0.006 | 0.009 | 2.830 | 0.041 |
| 200-4-0-stripe.jb2 (--dead-refs) | 15.353 | 14.690 | 0.96× | yes | 0.011 | 0.015 | 12.724 | 0.080 |
| 200-lossless.jb2 | 20.539 | 27.482 | 1.34× | yes | 0.007 | 0.009 | 25.049 | 0.103 |
| 600-6-45.jb2 | 147.791 | 195.531 | 1.32× | yes | 0.009 | 0.012 | 193.814 | 0.665 |
| 600-lossless.jb2 | 173.337 | 220.914 | 1.27× | yes | 0.008 | 0.010 | 215.096 | 0.480 |
| obj209.jb2e | 25.457 | 29.654 | 1.16× | yes | 0.009 | 0.009 | 27.816 | 0.184 |
| obj9.jb2e | 6.504 | 10.760 | 1.65× | yes | 0.007 | 0.009 | 8.940 | 0.236 |
| obj7.jb2e | 28.838 | 35.050 | 1.22× | yes | 0.008 | 0.008 | 32.279 | 0.233 |
| obj17.jb2e | 10.912 | 15.541 | 1.42× | yes | 0.010 | 0.012 | 13.951 | 0.147 |

17/17 validated, 15 within 2×.

### Matched in-process results at bf0d7c5

2026-12-22T17:40:21.150530+00:00 · Linux-7.0.14-sailor.8-arm64-16k-aarch64-with-glibc2.41 · jbig2dec 0.20 · leanprover/lean4:v4.36.0
Reference library libjbig2dec.so.0. Both timers include fresh decoder setup, globals and page retrieval. File I/O, PBM formatting and reporting are excluded.

Single-thread in-process decode medians over 21 runs. Stage times from the separate Lean warm-up. All times in ms.

| input | jbig2dec | Lean | ratio | ≤2× | parse | validate | decode | output |
|---|---:|---:|---:|---|---:|---:|---:|---:|
| annex-h.jbig2 | 0.118 | 0.150 | 1.27× | yes | 0.013 | 0.017 | 0.295 | 0.041 |
| 042_1.jb2 | 13.792 | 16.041 | 1.16× | yes | 0.008 | 0.010 | 16.066 | 0.084 |
| 042_10.jb2 | 6.520 | 11.039 | 1.69× | yes | 0.008 | 0.011 | 11.646 | 0.121 |
| 042_11.jb2 | 3.864 | 7.725 | 2.00× | yes | 0.006 | 0.010 | 8.052 | 0.110 |
| 042_22.jb2 | 48.358 | 30.057 | 0.62× | yes | 0.008 | 0.014 | 29.692 | 0.160 |
| 042_3.jb2 | 3.773 | 5.066 | 1.34× | yes | 0.007 | 0.010 | 5.127 | 0.115 |
| 042_9.jb2 | 15.105 | 18.613 | 1.23× | yes | 0.011 | 0.014 | 18.351 | 0.090 |
| amb_1.jb2 | 2.493 | 3.307 | 1.33× | yes | 0.008 | 0.011 | 3.471 | 0.041 |
| amb_2.jb2 | 1.820 | 2.780 | 1.53× | yes | 0.006 | 0.013 | 3.177 | 0.043 |
| 200-4-0-stripe.jb2 (--dead-refs) | 15.404 | 13.215 | 0.86× | yes | 0.014 | 0.015 | 13.436 | 0.135 |
| 200-lossless.jb2 | 21.392 | 27.372 | 1.28× | yes | 0.009 | 0.011 | 27.336 | 0.141 |
| 600-6-45.jb2 | 164.405 | 214.926 | 1.31× | yes | 0.009 | 0.012 | 219.636 | 0.529 |
| 600-lossless.jb2 | 196.315 | 250.661 | 1.28× | yes | 0.008 | 0.011 | 267.440 | 0.959 |
| obj209.jb2e | 30.646 | 31.713 | 1.03× | yes | 0.007 | 0.009 | 34.480 | 0.131 |
| obj9.jb2e | 6.663 | 9.998 | 1.50× | yes | 0.009 | 0.010 | 10.137 | 0.191 |
| obj7.jb2e | 29.978 | 35.180 | 1.17× | yes | 0.008 | 0.009 | 38.000 | 0.183 |
| obj17.jb2e | 10.185 | 13.814 | 1.36× | yes | 0.008 | 0.012 | 14.617 | 0.163 |

17/17 validated, 17 within 2×.

`042_11` passed by only 0.055 percentage points of the reference time.
Its unrounded ratio was 1.99945. The profile attributed 32% of instructions
to the MMR row loop, with additional time spent in run decoding and
bit-by-bit Huffman lookahead. This margin is too small for a repeatable
result on a shared machine. A further pass targets these costs.

On a separate multipage check, a sequential file with four copies of the
page information and generic image from `042_1` produced identical packed
rasters in both modes. With two Lean threads, after one warm-up and nine
alternating runs, median decode times were 69.54 ms for `decodeFile` and
35.72 ms for `decodeFileParallel`. This comparison is separate from the
single-thread target.

## M10 verification at 6aac39a

The MMR short-run path, Huffman lookahead and symbol-code setup reduced
the instruction count on `042_11` from 171.35 million to 144.85 million.
The first 21-pair run during competing builds validated all pages but missed
on `042_11` (2.38×). Reference samples for that input ranged from 4.6 to
22.0 ms. After the load subsided we pinned both workers to the same CPU
for all 17 entries, without changing the inputs, sample count or threshold.

```sh
taskset -c 5 scripts/bench.sh --in-process --runs 21 --check
taskset -c 5 scripts/bench.sh --runs 9
```

### Decoder calls

2026-12-22T18:23:19.647277+00:00 · Linux-7.0.14-sailor.8-arm64-16k-aarch64-with-glibc2.41 · jbig2dec 0.20 · leanprover/lean4:v4.36.0
Reference library libjbig2dec.so.0. Both timers include fresh decoder setup, globals and page retrieval. File I/O, PBM formatting and reporting are excluded.

Single-thread in-process decode medians over 21 runs. Stage times from the separate Lean warm-up. All times in ms.

| input | jbig2dec | Lean | ratio | ≤2× | parse | validate | decode | output |
|---|---:|---:|---:|---|---:|---:|---:|---:|
| annex-h.jbig2 | 0.119 | 0.143 | 1.20× | yes | 0.011 | 0.015 | 0.270 | 0.021 |
| 042_1.jb2 | 13.638 | 15.862 | 1.16× | yes | 0.008 | 0.010 | 15.996 | 0.096 |
| 042_10.jb2 | 6.408 | 10.825 | 1.69× | yes | 0.007 | 0.010 | 11.036 | 0.062 |
| 042_11.jb2 | 3.869 | 6.406 | 1.66× | yes | 0.006 | 0.011 | 6.672 | 0.061 |
| 042_22.jb2 | 45.877 | 28.527 | 0.62× | yes | 0.008 | 0.011 | 28.469 | 0.096 |
| 042_3.jb2 | 3.751 | 4.733 | 1.26× | yes | 0.007 | 0.010 | 4.892 | 0.057 |
| 042_9.jb2 | 14.060 | 17.212 | 1.22× | yes | 0.012 | 0.012 | 17.513 | 0.081 |
| amb_1.jb2 | 2.323 | 3.144 | 1.35× | yes | 0.007 | 0.010 | 3.278 | 0.046 |
| amb_2.jb2 | 1.723 | 2.381 | 1.38× | yes | 0.006 | 0.010 | 2.477 | 0.034 |
| 200-4-0-stripe.jb2 (--dead-refs) | 14.368 | 12.387 | 0.86× | yes | 0.010 | 0.012 | 12.577 | 0.082 |
| 200-lossless.jb2 | 19.329 | 24.602 | 1.27× | yes | 0.007 | 0.011 | 24.982 | 0.102 |
| 600-6-45.jb2 | 142.740 | 189.834 | 1.33× | yes | 0.007 | 0.011 | 188.299 | 0.522 |
| 600-lossless.jb2 | 168.199 | 215.232 | 1.28× | yes | 0.007 | 0.009 | 214.042 | 0.458 |
| obj209.jb2e | 24.185 | 26.614 | 1.10× | yes | 0.007 | 0.008 | 27.157 | 0.182 |
| obj9.jb2e | 5.593 | 8.326 | 1.49× | yes | 0.007 | 0.009 | 8.538 | 0.123 |
| obj7.jb2e | 26.828 | 31.157 | 1.16× | yes | 0.007 | 0.009 | 31.267 | 0.153 |
| obj17.jb2e | 9.589 | 12.824 | 1.34× | yes | 0.007 | 0.009 | 13.052 | 0.145 |

17/17 validated, 17 within 2×.

### Whole processes including startup and output

2026-12-22T18:23:46.502274+00:00 · Linux-7.0.14-sailor.8-arm64-16k-aarch64-with-glibc2.41 · jbig2dec 0.20 · leanprover/lean4:v4.36.0

Single-thread process medians over 9 runs. Stage times from the separate Lean warm-up. All times in ms.

| input | jbig2dec | Lean | ratio | ≤2× | parse | validate | decode | output |
|---|---:|---:|---:|---|---:|---:|---:|---:|
| annex-h.jbig2 | 0.480 | 1.399 | 2.92× | no | 0.011 | 0.016 | 0.280 | 0.022 |
| 042_1.jb2 | 14.290 | 17.772 | 1.24× | yes | 0.007 | 0.009 | 16.128 | 0.115 |
| 042_10.jb2 | 6.948 | 12.532 | 1.80× | yes | 0.007 | 0.010 | 10.910 | 0.079 |
| 042_11.jb2 | 4.403 | 8.127 | 1.85× | yes | 0.007 | 0.011 | 6.706 | 0.067 |
| 042_22.jb2 | 46.564 | 30.495 | 0.65× | yes | 0.008 | 0.011 | 28.702 | 0.105 |
| 042_3.jb2 | 4.225 | 6.156 | 1.46× | yes | 0.008 | 0.012 | 5.034 | 0.091 |
| 042_9.jb2 | 14.509 | 19.011 | 1.31× | yes | 0.012 | 0.014 | 17.466 | 0.080 |
| amb_1.jb2 | 2.788 | 4.571 | 1.64× | yes | 0.007 | 0.010 | 3.182 | 0.050 |
| amb_2.jb2 | 2.123 | 3.952 | 1.86× | yes | 0.007 | 0.011 | 2.586 | 0.111 |
| 200-4-0-stripe.jb2 (--dead-refs) | 14.914 | 14.131 | 0.95× | yes | 0.010 | 0.013 | 12.432 | 0.082 |
| 200-lossless.jb2 | 20.499 | 27.005 | 1.32× | yes | 0.008 | 0.009 | 26.185 | 0.124 |
| 600-6-45.jb2 | 200.517 | 251.934 | 1.26× | yes | 0.007 | 0.010 | 194.430 | 0.761 |
| 600-lossless.jb2 | 274.945 | 347.613 | 1.26× | yes | 0.008 | 0.011 | 387.624 | 4.613 |
| obj209.jb2e | 41.353 | 49.103 | 1.19× | yes | 0.008 | 0.009 | 49.025 | 0.171 |
| obj9.jb2e | 9.193 | 15.017 | 1.63× | yes | 0.009 | 0.011 | 13.040 | 0.191 |
| obj7.jb2e | 47.130 | 58.883 | 1.25× | yes | 0.008 | 0.011 | 54.378 | 4.225 |
| obj17.jb2e | 15.567 | 21.902 | 1.41× | yes | 0.007 | 0.009 | 18.593 | 0.188 |

17/17 validated, 16 within 2×.
