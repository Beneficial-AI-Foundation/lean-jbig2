# Test corpus

Plan.md §8.1 (Annex H example), §8.2 (conformance streams), §8.4 (PDF corpus), §8.6
(benchmark set); §10 and §11 on the licensing of test data. Tasks 0.6 (file-format sources)
and 0.8 (the PDF corpus, group `pdf_jbig2`) of the ledger.

## What is committed

Only `corpus/manifest.json`. Every file it lists is downloaded into the git-ignored
`corpus/files/<path>` and verified by size and SHA-256. **Nothing downloaded is committed**,
whatever its licence: one rule for the whole corpus, so that no licence question can arise
from the repository itself. Sources whose files carry no licence are fetch-only by
necessity; the others are fetch-only by this rule.

## Fetching

```
python3 -I scripts/fetch-corpus.py                     # download missing/wrong files, extract ZIP members, verify all
python3 -I scripts/fetch-corpus.py --check             # verify only, no network, no writes; exit 1 on any failure
python3 -I scripts/fetch-corpus.py --group serenity    # restrict to a group (repeatable)
python3 -I scripts/fetch-corpus.py --role bench        # restrict to a role (repeatable)
python3 -I scripts/fetch-corpus.py --only 042_         # restrict to paths containing TEXT (repeatable)
python3 -I scripts/fetch-corpus.py --check --root DIR  # verify a copy somewhere else
python3 -I scripts/fetch-corpus.py --list --role bench # list entries, no I/O on files
```

The script uses the Python standard library and builds on jpeg2000-lean@e8114f5
`scripts/fetch-corpus.py`. Paths resolve from the script's location. Each run checks
the manifest for required fields, declared roles and unique relative paths within each
group. GitHub URLs must use `raw.githubusercontent.com` and include the pinned commit.
The only other allowed URL is the exact ITU attachment for the pinned T.88 edition.

The fetcher verifies the size and SHA-256 of each download in `<target>.part` before
renaming it into place. It deletes rejected downloads and replaces corrupt local files.
For ZIP members it writes only to listed `extract_to` paths, verifying each enclosing
archive before opening it. Selecting a nested file includes all its enclosing archives.
`--check` verifies the same files locally without network access or writes.

A group with status `unavailable` is reported on every run (`UNAVAILABLE group …`) and is
not a failure. The last line is always
`<mode>: N files verified (B bytes; D downloaded files, A archive members) under <dir>; F fetched; X extracted; K failed; U groups unavailable`.

## Sources (groups of the manifest)

All GitHub sources are pinned by full commit SHA and fetched from
`https://raw.githubusercontent.com/<owner>/<repo>/<sha>/<path>`; the local path is
`<group>/<path in the repository>`. When the manifest was built (2026-12-16) each GitHub download
was also checked against the git blob SHA-1 of the pinned tree (recorded as
`git_blob_sha1`, not checked by the fetcher).

| group | source, pinned commit | licence | files | status |
|---|---|---|---|---|
| `jbig2dec` | [ArtifexSoftware/jbig2dec](https://github.com/ArtifexSoftware/jbig2dec) `27817ffbb6aa4ba9d3ef4601538c1f83a74de5b9` (2026-10-13) | AGPL-3.0-or-later (jbig2dec `LICENSE`) | 2: `annex-h.jbig2`, `LICENSE` | available |
| `jbig2dec-checksums` | same commit, `test_jbig2dec.py` | AGPL-3.0-or-later | 1 (+ 67 checksums copied into the manifest) | available |
| `artifex-tests` | [ArtifexSoftware/tests](https://github.com/ArtifexSoftware/tests) `f7d5087d3d6c236707842dcd428818c6cb8fb041` (2023-05-19), `jbig2/` and `README.txt` | **none stated** | 34 + 40 extracted ZIP members | available |
| `serenity` | [SerenityOS/serenity](https://github.com/SerenityOS/serenity) `5ed6498235ddb6ef5aef8a80a5f0d3863b70e0e5` (2026-12-15), `Tests/LibGfx/test-inputs/jbig2/` | BSD-2-Clause | 254 | available |
| `hayro-jbig2` | [LaurenzV/hayro](https://github.com/LaurenzV/hayro) `82b252bc7431a7ba9e196620ae2a278d33e8905d` (2026-12-15), `hayro-jbig2/tests/` | Apache-2.0 OR MIT (crate licence; assets carry no separate notice) | 216 | available |
| `pdf_jbig2` | 12 GitHub repositories, each pinned by commit (see [below](#pdf_jbig2--the-pdf-corpus)) | per source | 153 PDFs + 2 streams; 160 embedded and 11 globals streams extracted | available |
| `t88-annex-k` | ITU-T T.88 (08/2018) Annex K attachment `T-REC-T.88-201808-I!!SOFT-ZST-E` | see [provenance](standard.md#11-verified-downloads) | 1 ZIP + 1 nested ZIP + 26 data files | available |

The fetcher verifies **730 files** (26,716,863 bytes), comprising 663 downloads
and 67 extracted ZIP members. This includes the original 702 files (17,087,605 bytes).
PDF extraction verifies another 171 files separately (below).

### `jbig2dec` — the Annex H.1 example

`annex-h.jbig2` (860 bytes) is the datastream of T.88 Annex H.1: 3 pages (64×56, 64×56,
37×8), segment types 0, 7, 16, 23, 39, 48, 49, 51. SerenityOS ships the identical bytes
(regenerated from its `json/annex-h.json`). SerenityOS's test states the expected result:
pages 1 and 2 decode to the same image and page 3 equals page 2 from offset (4, 1); these
facts are in the entry's `expect`. Annex H.1's own figures of the decoded pages live in the
standard (see `docs/standard.md`), not in this corpus. The licence is jbig2dec's (every file
of the repository is part of jbig2dec, AGPL v3 or later); the content is the example of the
ITU recommendation.

### `jbig2dec-checksums` — jbig2dec's expected decodes

`test_jbig2dec.py` lists 67 files of the UBC test set (it calls them `tests/ubc/<name>`):
the SHA-1 of each file and the SHA-1 that `jbig2dec -q -o /dev/null --hash <file>` prints.
Those values are copied into the manifest twice: as the group's `checksums` table (with the
named constants `known_042_DECODED`, `known_WHITE_PAGE_DECODED`, `known_amb_DECODED`), and as
`jbig2dec: {file_sha1, decoded_sha1}` on each matching stream entry or ZIP member of
`artifex-tests`. Every file SHA-1 matches the fetched file.

The decoded hash is SHA-1 over every page in output order, each page as jbig2dec's image
buffer: `height` rows of `ceil(width/8)` bytes, most significant bit first, 1 = black
(`jbig2dec.c` `hash_image`, `jbig2_image.c` `jbig2_image_new`) — that is, the raster of a
PBM P4 file without its header. Padding bits are whatever jbig2dec leaves there (zero in
practice); task 0.7 confirms this against a real run.

Caveat: `042_13` and `042_14` (symbol region with refinement/aggregation, MQ and Huffman)
are expected to hash to `known_WHITE_PAGE_DECODED`, a white page, while every other `042_*`
stream decodes to `known_042_DECODED`. That is jbig2dec's recorded behaviour, not
necessarily the correct decode: compare those two against the base bitmap and a second
oracle before treating the checksum as truth.

### `artifex-tests` — the UBC test bitstreams (fetch-only, no licence)

From `jbig2/` of ArtifexSoftware/tests (git.ghostscript.com, the original home, needs a
login). `index.html` (fetched, role `doc`) describes each stream; they were made in 1999 by
the UBC JBIG2 group with their "Power JBIG-2 Encoder":

| stream | feature (index.html) | stream | feature |
|---|---|---|---|
| `042_1` | generic region, MQ | `042_14` | symbol region, refinement/aggregation, Huffman |
| `042_2` | sequential file access | `042_15`–`042_17` | symbol region, strip size 2, 4, 8 |
| `042_3` | generic, MMR | `042_18` | symbol region, REFCORNER top-right |
| `042_4`–`042_6` | generic MQ, templates 1–3 | `042_19` | symbol region, transposed |
| `042_7` | generic MQ, non-standard AT pixels | `042_20` | symbol region, DSOFFSET −5 |
| `042_8` | generic MQ, TPGDON | `042_21` | generic refinement |
| `042_9` | generic MQ, striped (stripe 256; page height unknown) | `042_22` | refinement, RTEMPLATE 1 |
| `042_10` | symbol region (MQ) | `042_23` | refinement, non-standard AT |
| `042_11` | symbol region, Huffman | `042_24` | refinement, TPGRON |
| `042_12` | symbol region, SBREFINE | `042_25` | symbol region, inverted |
| `042_13` | symbol region, refinement/aggregation | `amb_1`, `amb_2` | halftone region, MQ / MMR |

All `042_*` pages are 1728×2339 (base bitmap `042.bmp`, 1 bpp, "f04_200", about 200 dpi);
`amb_*` pages are 800×1200 (base bitmap `amb.bmp`, 1 bpp). Each stream entry records its
page sizes, its `base_bitmap` (the encoder's input: equal to the decode for lossless coding,
per jbig2dec's checksums for every `042_*` except 13 and 14) and its jbig2dec checksums.

Archives (role `archive`, members listed under `members` with size and SHA-256):

* `jb2streams.zip` (29 members): the same 27 streams and 2 bitmaps, byte-identical to the
  loose files (`same_as`); nothing is extracted.
* `t89-halftone.zip` (43 members): 40 streams extracted to
  `artifex-tests/jbig2/t89-halftone/`: T.89 halftone streams `200-{2,3,4,5,6,8,10,20}-{0,45}`
  (no `200-2-45`), each also as `-stripe` (striped, page height unknown), at 1700×2200
  (200 dpi letter), `600-{6,10,20,30}-{0,45}` at 5100×6600 (600 dpi letter), and
  `200-lossless`, `600-lossless` (generic regions). Not extracted: `jb2dec.exe` (the 1999
  Windows decoder; never extracted or run), `t89-halftone.doc` and `t89-halftone.PDF` (the
  latter identical to the loose `t89-halftone.pdf`, role `doc`).

Licence: none stated. `README.txt` says the repository's files are "publicly accessible,
selected from submissions to our bug database and other sources"; GitHub's metadata shows
AGPL-3.0 for the repository but its tree has no licence file at the pinned commit. Treated as
all rights reserved by their authors: fetched by URL, never committed or redistributed.

### `serenity` — SerenityOS's JSON-described streams (BSD-2-Clause)

118 streams: `annex-h.jbig2` and 117 `bitmap-*.jbig2`, each generated by
`Userland/Utilities/jbig2-from-json.cpp` from `json/<name>.json` (role
`stream-description`, linked as `description`), using the encoder inputs in `json/`
(9 BMP, 5 PNG; role `encoder-input`). They cover every region type, Huffman tables
(standard and custom), refinement and aggregation, halftones (incl. 10 bit planes, MMR,
skip, grid), striping and unknown page height, composition operators, random-access
organisation and 32-bit page association. They do **not** cover the extended template
(Amd 2) or colour (`TestImageDecoder.cpp`: "Missing tests for things that aren't
implemented yet: exttemplate, colors"); hayro's `generic_template0_ext*` streams do cover the
extended template. Expected result
(`TestImageDecoder.cpp`, fetched as role `doc`): every `bitmap-*.jbig2` decodes to exactly
one 399×400 page equal pixel for pixel to `Tests/LibGfx/test-inputs/bmp/bitmap.bmp` (1 bpp,
role `reference-image`); recorded as `expect` on each entry.

### `hayro-jbig2` — hayro's test streams (Apache-2.0 OR MIT)

192 streams generated by hayro's own test encoder (`tests/README.md` gives each one's
provenance: rewritten SerenityOS cases, coverage cases, hayro-specific cases) and 4
reference PNGs (`honeycomb`, `maze`, `sphere`, `truchet`; a pixel is black when its luma is
below 128). The expectation of each stream, read from the Rust test modules (fetched, role
`doc`), is recorded as `hayro: {test, mode, references, crop, memory_limit}`:

| mode | streams | role | meaning |
|---|---|---|---|
| `strict` | 159 | `conformance` | decodes in strict mode to the reference(s) (one per page; `crop` = sub-rectangle x, y, w, h of the reference; one runs under a memory limit) |
| `lenient` | 20 | `lenient` | decodes to the reference only in lenient mode |
| `error` | 7 | `malformed`, `fuzz-seed` | decoding must fail |
| `memory-limit-exceeded` | 6 | `memory-limit`, `fuzz-seed` | decoding must fail with the given memory limit |

The crate is dual-licensed Apache-2.0 OR MIT (`LICENSE-APACHE`, `LICENSE-MIT` fetched as
role `notice`); the test assets carry no separate notice and are taken to be covered.

### `pdf_jbig2` — the PDF corpus

Plan §8.4: JBIG2 images as PDFs store them (ISO 32000-1 §7.4.7: embedded organisation, no
file header, global segments in a separate `/JBIG2Globals` stream). Unlike the other groups,
this one has several sources; the group-level `repository`/`commit` are `null` and
`sources.<name>` holds `repository`, `commit`, `commit_date`, `url_prefix`, `licence` for
each. Local paths are `pdf_jbig2/<source>/<repository path>`. Every PDF stored in the
pinned trees was scanned with `extract-pdf-jbig2.py --list` (3211 PDFs, including the whole
of ArtifexSoftware/tests, hayro's `tests/` and pdfium_tests); every PDF with a `/JBIG2Decode`
image is listed (role `pdf-source`), except byte-identical duplicates.

| source | repository, pinned commit | licence | files | images / with globals |
|---|---|---|---|---|
| `pdf.js` | [mozilla/pdf.js](https://github.com/mozilla/pdf.js) `79cabe3657648676ceaeb76d3677fd1abff73e77` (2026-12-15) | Apache-2.0 | 104 | 111 / 1 |
| `pdfium` | [chromium/pdfium](https://github.com/chromium/pdfium) `a84323421e94f484faca52dd9d027934eba42ab8` (2025-11-19, archived mirror) | BSD-3-Clause | 5 | 4 / 2 |
| `pdfium_tests` | [QPDFium/pdfium_tests](https://github.com/QPDFium/pdfium_tests) `cb0e8e2cb824a72af6d23a472373484cb31fa288` (2021-10-15, third-party import) | BSD-3-Clause | 1 | 1 / 0 |
| `artifex-tests` | [ArtifexSoftware/tests](https://github.com/ArtifexSoftware/tests) `f7d5087d3d6c236707842dcd428818c6cb8fb041` (2023-05-19) | none stated | 28 | 29 / 0 |
| `ocrmypdf` | [ocrmypdf/OCRmyPDF](https://github.com/ocrmypdf/OCRmyPDF) `208b91959a73bb11ffd5d3203df507bb8487787a` (2026-12-06) | GFDL-1.2-or-later OR CC-BY-SA-3.0 (REUSE.toml) | 6 | 6 / 2 |
| `pikepdf` | [pikepdf/pikepdf](https://github.com/pikepdf/pikepdf) `b4fcd53263da768754711758a868e8a29c4d4501` (2026-12-15) | CC-PDDC; GFDL-1.2-or-later OR CC-BY-SA (REUSE.toml, per file) | 2 | 2 / 1 |
| `serenity` | [SerenityOS/serenity](https://github.com/SerenityOS/serenity) `5ed6498235ddb6ef5aef8a80a5f0d3863b70e0e5` (2026-12-15) | BSD-2-Clause | 2 | 2 / 2 |
| `pdfminer` | [pdfminer/pdfminer.six](https://github.com/pdfminer/pdfminer.six) `0bd92531dde2a51931503ddfacf26d8c529c0b63` (2026-11-23) | MIT | 1 | 1 / 1 |
| `pdfbox` | [apache/pdfbox](https://github.com/apache/pdfbox) `335b9427968ab3340955a699adc56b61d930484d` (2026-12-15) | Apache-2.0 | 1 | 1 / 0 |
| `pdfbox-jbig2` | [apache/pdfbox-jbig2](https://github.com/apache/pdfbox-jbig2) `8fd4cc08c17a5202155688f9cbad34985fc44cdb` (2026-12-10) | Apache-2.0 | 2 (`21.jb2` embedded stream, `21.glob` its globals) | — |
| `hayro` | [LaurenzV/hayro](https://github.com/LaurenzV/hayro) `82b252bc7431a7ba9e196620ae2a278d33e8905d` (2026-12-15) | Apache-2.0 OR MIT | 2 | 2 / 1 |
| `itext` | [itext/itext-java](https://github.com/itext/itext-java) `3043618466709a060607654a2b3237db76d30836` (2026-12-14) | AGPL-3.0-or-later | 1 | 1 / 1 |

What is in it:

* pdf.js `bitmap-*.pdf` (96): SerenityOS's test streams wrapped in PDFs (the role pdfium_tests
  `third_party/jbig2` plays for PDFium); each decodes with jbig2dec exactly as the
  `serenity/…/<same name>.jbig2` file does (`reference` on the image). Also
  `issue12963.pdf` (8 images of 2480×3506, A4 at 300 dpi), `issue3371.pdf` (encrypted; its password from
  pdf.js `test/test_manifest.json` is recorded as `pdf_password`), `issue17871_*`,
  `issue20439`, `jbig2_symbol_offset`, `perf_codecs_jbig2` (2550×3300) and
  `jbig2_file_header.pdf`, whose stream wrongly starts with a JBIG2 file header (jbig2dec
  `-e` rejects it; Plan §9 wants it handled).
* ArtifexSoftware/tests `pdf/Jbig2_042_*.pdf`, `Jbig2_amb_*.pdf` (27): the UBC streams as
  embedded streams; each decodes with jbig2dec to the `decoded_sha1` of the matching
  `artifex-tests` stream (`reference`), `042_13`/`042_14` included (the white page).
  `Ghent_V5.0/GWG173_JBIG2_compression_X4.pdf`: two tiny images.
* Real pages at 300 dpi (2550×3300): OCRmyPDF's `linn`, `cardinal`, `skew`, `rotated_skew`
  (the same page, © 1985 Forat Electronics: a generic region, the same 71 KB stream in each) and `jbig2.pdf`,
  `jbig2_baddevicen.pdf` (the same page symbol-coded with a 28.8 KB `/JBIG2Globals`).
* Other streams with globals: pikepdf `jbig2global.pdf` (4000×2864), pdfminer
  `pdf-with-jbig2.pdf` (3296×2551, `/ImageMask`), hayro `image_jbig2_crash.pdf`
  (1747×2554, `ASCIIHexDecode` before `/JBIG2Decode`, 80 KB globals), iText
  `jbig2decode.pdf` (2528×3312), SerenityOS `jbig2-globals*.pdf` (one with an empty globals
  stream), PDFium `bug_631912`, `bug_1087`, pdfbox-jbig2 `21.jb2` + `21.glob`.
* PDFium bug reproducers: `bug_552046.pdf` (`/Filter [/JBIG2Decode /DCTDecode]`, skipped by the
  extractor with that reason), `bug_674771.pdf` (`/Width`/`/Height` 400×400, page
  information 3562×851), `bug_867501.pdf` (wrong `/Length`, jbig2dec fails),
  and pdfium_tests `bug_880920.pdf` (3300×2550).

#### Extracted streams: `scripts/extract-pdf-jbig2.py`

The embedded streams cannot be downloaded: they are derived from the PDFs. They are listed
in the manifest all the same, under each PDF's `jbig2_extract`:

| field | meaning |
|---|---|
| `dir` | output directory, `pdf_jbig2/extracted/<source>/<repository path without .pdf>` |
| `images[]` | `object`, `width`, `height`, `bits_per_component`, `image_mask`, `decode`, `colorspace`, `filters` (the image dictionary); `stream` and `globals` (`path`, `size`, `sha256`; globals also `object`), `segment_types` / `globals_segment_types` (segment types in order, read at build time), `jbig2dec` (jbig2dec 0.20 `-e --hash`: `decoded_sha1`, decoded `page` size, error `messages`, `note` if the page size is not `/Width`×`/Height`), `reference` (the file-format stream it wraps and whether jbig2dec decodes both alike), `bench` |
| `skipped[]` | JBIG2 images the extractor skips, and why |

`fetch-corpus.py` neither produces nor checks them (it only downloads and unzips; parsing a
PDF needs more than the standard library should do in the fetcher). Instead:

```
python3 -I scripts/fetch-corpus.py --group pdf_jbig2          # download the PDFs
python3 -I scripts/extract-pdf-jbig2.py --manifest            # extract every pdf-source into corpus/files/<dir>, verify
python3 -I scripts/extract-pdf-jbig2.py --manifest --check    # verify the extracted files only (no writes)
python3 -I scripts/extract-pdf-jbig2.py --out DIR some.pdf    # any PDF: DIR/some/obj<N>.jb2e, obj<G>.globals, obj<N>.json, index.json
python3 -I scripts/extract-pdf-jbig2.py --list some.pdf       # what it would extract
```

The extractor uses `qpdf --json=2 --json-stream-data=inline --decode-level=none` when `qpdf`
is on PATH (xref and object streams, damaged files, encryption), else a pure-Python reader
(scans for `N G obj`, reads streams by `/Length` or up to `endstream`, expands object
streams; no decryption). On this corpus both readers give byte-identical results except for
the encrypted `issue3371.pdf`, which needs qpdf: without qpdf, `--manifest` reports it as
`SKIP` (not a failure) and does not verify its files, so CI should install qpdf. Filters before
`/JBIG2Decode` are applied (Flate and LZW without predictor, ASCIIHex, ASCII85, RunLength);
anything else skips the image with a reason. Each `/JBIG2Globals` stream is written once
(`obj<G>.globals`) and named by every image that uses it. Decode an extracted image with
`jbig2dec -e [obj<G>.globals] obj<N>.jb2e`.

Totals: 160 embedded streams (157 decode with jbig2dec to a page of exactly `/Width` ×
`/Height`; the three others are `jbig2_file_header`, `bug_674771`, `bug_867501`) and 11
globals streams, 1,963,795 bytes in all. jbig2dec prints errors for 22 of them (the
refinement streams of SerenityOS's set, `042_13`/`042_14`, the two malformed ones): its
hash is recorded but is not an expected result there.

#### Not included (recorded under the group's `not_included`)

* pdf.js `JBIG2Globals.pdf.link` → <https://github.com/pdfminer/pdfminer.six/files/8399364/64.pdf>,
  a scanned page of 5188×6930 with a 315 KB globals stream (inspected once: 444,161 bytes,
  SHA-256 `19c9ab32…28eb`). It is a GitHub issue attachment, not a raw URL pinned to a commit,
  so the fetcher excludes it.
* pdf.js `jbig2_huffman_1/2.pdf.link` (web.archive.org) and the other `.link` files: not
  GitHub, not fetched.
* pdfium_tests `third_party/jbig2`: only on pdfium.googlesource.com (the GitHub import ends in
  2021); pdf.js `bitmap-*.pdf` cover the same SerenityOS streams.
* PDFium `testing/resources/*.in` with JBIG2 (7 templates): PDFs only after PDFium's
  `fixup_pdf_template.py`.
* pdfbox-jbig2 `src/test/resources/images/*.jb2`: file-format streams (scanned pages, up to
  15 pages), not PDF; a candidate for a later file-format group.
* Duplicates: pikepdf `pdfa/jbig2.pdf` (= OCRmyPDF `jbig2.pdf`); iText `jbig2decode.jbig2`
  (= the stream extracted from `jbig2decode.pdf`).
* `artifex-tests/jbig2/t89-halftone.pdf` has no JBIG2 image (it documents the T.89 set).

### `t88-annex-k` — T.88 Annex K conformance data

Run the following commands to fetch just the Annex K group and verify it offline.

```sh
python3 -I scripts/fetch-corpus.py --group t88-annex-k
python3 -I scripts/fetch-corpus.py --group t88-annex-k --check
```

The group pins the [ITU attachment](https://www.itu.int/rec/T-REC-T.88-201808-I/en)
obtained on 2026-12-16. See the [download records](standard.md#11-verified-downloads)
for the independent package hash. Under `corpus/files/t88-annex-k/` the fetcher
stores `t88.zip` and extracts only `Software/JBIG2_ConformanceData-A20180829.zip`
from it. The documents, copyright notice and sample software stay inside the package.
The fetcher never executes downloaded code.

The nested archive and its 26 data files use their original basenames in the same
directory. The manifest pins every size and SHA-256. The ten `.jb2` streams have role
`conformance`, the twelve output BMPs have role `reference-image` and the four input
BMPs have role `encoder-input`. For example, `--only codeStreamTest1_TT1.jb2` selects
one stream and both ZIPs. Verification checks file integrity. Comparing decoded
pixels with the reference images is a separate conformance test.

## Benchmark set (Plan §8.6)

Role `bench`, also listed in the manifest's `benchmark.files` with a reason each:

| path | why |
|---|---|
| `jbig2dec/annex-h.jbig2` | multi-page; symbol + text, pattern + halftone, generic |
| `artifex-tests/jbig2/042_1.jb2` | generic MQ, template 0, 1728×2339 (~200 dpi) |
| `artifex-tests/jbig2/042_3.jb2` | generic MMR |
| `artifex-tests/jbig2/042_9.jb2` | generic MQ, striped, unknown page height |
| `artifex-tests/jbig2/042_10.jb2` | symbol dictionary + text region, MQ |
| `artifex-tests/jbig2/042_11.jb2` | symbol dictionary + text region, Huffman |
| `artifex-tests/jbig2/042_22.jb2` | text region with refinement, RTEMPLATE 1 |
| `artifex-tests/jbig2/amb_1.jb2`, `amb_2.jb2` | halftone, MQ / MMR |
| `artifex-tests/jbig2/t89-halftone/200-lossless.jb2` | generic, 1700×2200 (200 dpi) |
| `artifex-tests/jbig2/t89-halftone/600-lossless.jb2` | generic, 5100×6600 (600 dpi), 1.1 MB |
| `artifex-tests/jbig2/t89-halftone/600-6-45.jb2` | halftone at 600 dpi, the largest halftone stream |
| `artifex-tests/jbig2/t89-halftone/200-4-0-stripe.jb2` | halftone at 200 dpi, striped |

From the PDF corpus (task 0.8), PDF-embedded streams extracted by
`scripts/extract-pdf-jbig2.py` (they fill the two gaps of the file-format sources: a 300 dpi
page and separate globals). Their `benchmark.files` entries carry `embedded: true`,
`derived_from` (the PDF) and `globals` (the `/JBIG2Globals` stream, if any); decode them with
`jbig2dec -e [globals] stream`. They exist only after `extract-pdf-jbig2.py --manifest`.

| path (under `pdf_jbig2/extracted/`) | why |
|---|---|
| `pdf.js/test/pdfs/issue12963/obj209.jb2e` | A4 page at 300 dpi (2480×3506), generic region, no globals |
| `ocrmypdf/tests/resources/linn/obj7.jb2e` | letter page at 300 dpi (2550×3300), generic region, 71 KB |
| `ocrmypdf/tests/resources/jbig2/obj9.jb2e` + `obj11.globals` | the same page symbol-coded (OCRmyPDF/jbig2enc): symbol dictionary in `/JBIG2Globals` (28.8 KB) + text region |
| `pikepdf/tests/resources/jbig2global/obj17.jb2e` + `obj22.globals` | 4000×2864, symbol dictionary in `/JBIG2Globals` (47.9 KB) + text region |

## Manifest format (`version: 1`)

Top level: `description`; `roles` (name → meaning); `groups` (name → group);
`benchmark` (`plan`, `description`, `files`: `{path, why, from_archive?}` or, for a stream
extracted from a PDF, `{path, why, embedded: true, derived_from, globals?}`).

A group: `description`, `plan` (Plan sections), `status` (`available` or `unavailable`),
`repository`, `commit`, `commit_date`, `url_prefix`, `licence` (`id`, `text`),
`redistributable_here` (always `false`), `files`; an unavailable group adds `attempts`
(`date`, `url`, `result`), `contents` and `todo`; `jbig2dec-checksums` adds `checksums` and
`checksum_constants`. `pdf_jbig2` has several sources: its `repository`, `commit`,
`commit_date`, `url_prefix` are `null`, and it adds `sources` (name → those four fields,
`licence`, `files`) and `not_included` (`what`, `url`, `date`, `result`, `why`).

The ITU group and file use `edition` (`T-REC-T.88-201808-I`) in place of Git metadata.
An extracted archive member may itself have a `members` list with the same schema.

A file entry:

| field | meaning |
|---|---|
| `path` | relative to `corpus/files/`: `<group>/<repository path>` |
| `url`, `commit` or `edition` | raw URL at the pinned commit or the official ITU attachment URL and edition |
| `sha256`, `size` | what the fetcher verifies |
| `git_blob_sha1` | blob id in the pinned tree (provenance; not checked by the fetcher) |
| `licence` | short licence id (`AGPL-3.0-or-later`, `none-stated`, `BSD-2-Clause`, `Apache-2.0 OR MIT`, …); details in the group's (for `pdf_jbig2`: the source's) `licence.text` |
| `roles` | `conformance`, `lenient`, `malformed`, `memory-limit`, `reference-image`, `checksum`, `archive`, `stream-description`, `encoder-input`, `bench`, `fuzz-seed`, `doc`, `notice`, `pdf-source`, `embedded-stream`, `globals` |
| `pages` | page sizes (`width`, `height`; `null` = unknown height, striped) from the page information segments, read at manifest build time |
| `expect` | stated expected result (pages, sizes, reference, note) |
| `base_bitmap` | `artifex-tests` streams: the encoder's input bitmap |
| `jbig2dec` | `file_sha1`, `decoded_sha1` (`jbig2dec --hash`), `decoded_name` |
| `description` | `serenity` streams: the JSON they were generated from |
| `hayro` | `hayro-jbig2` streams: `test`, `mode`, `references`, `crop`, `memory_limit` |
| `bench` | why the file is in the benchmark set |
| `source` | `pdf_jbig2`: the key of its source in the group's `sources` |
| `jbig2_extract` | `pdf_jbig2` PDFs: what `extract-pdf-jbig2.py` extracts (`dir`, `images`, `skipped`; see the group's section) |
| `pdf_password` | `pdf_jbig2`: password of an encrypted PDF (from the source's test manifest) |
| `segment_types`, `globals` | `pdf_jbig2` embedded streams downloaded as is: their segment types and their globals file |
| `members` | archives: `name`, `size`, `sha256`, and either `extract_to` (+ `roles`, `pages`, `jbig2dec`, `bench`), `same_as` (identical to a fetched file), or `note` (not extracted, why) |

Fuzzing seeds (role `fuzz-seed`): `annex-h.jbig2` and the two ZIPs, which is what the OSS-Fuzz
project `jbig2dec` seeds from, plus hayro's malformed and memory-limit streams.

## Not included here

* What `pdf_jbig2` leaves out: see its "Not included" list above.
* Generated streams are produced locally. See [the mutation tests](fuzzing.md) and `scripts/diff-generated.py`.
