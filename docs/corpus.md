# Test corpus

Plan.md §8.1 (Annex H example), §8.2 (conformance streams), §8.6 (benchmark set); §10 and
§11 on the licensing of test data. Task 0.6 of the ledger; task 0.8 adds the PDF corpus
(group `pdf_jbig2`).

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

Standard library only; adapted from jpeg2000-lean@e8114f5 `scripts/fetch-corpus.py`. Paths
resolve from the script's location, not the current directory. Every run first validates
the manifest (each file has `path`, `url`, `commit`, `sha256`, `size`, `licence`, `roles`;
the URL is pinned to the entry's commit and starts with `https://raw.githubusercontent.com/`;
paths are relative, without `..`, unique and inside their group; roles are declared) and
stops with exit 1 on any problem. A download goes to `<target>.part`, is rejected and
deleted if it is larger than the manifest size or its SHA-256 differs, and only then is
renamed into place. In fetch mode a present file with the wrong size or hash is reported,
deleted and fetched again. ZIP members with an `extract_to` path are extracted (with
`zipfile`, from an archive that passed its own hash check) to that path and verified the
same way; other members are listed only. `--check` never touches the network or the files.
A group with status `unavailable` is reported on every run (`UNAVAILABLE group …`) and is
not a failure. The last line is always
`<mode>: N files verified (B bytes; D downloaded files, A archive members) under <dir>; F fetched; X extracted; K failed; U groups unavailable`.

## Sources (groups of the manifest)

All GitHub sources are pinned by full commit SHA and fetched from
`https://raw.githubusercontent.com/<owner>/<repo>/<sha>/<path>`; the local path is
`<group>/<path in the repository>`. When the manifest was built (2026-12-16) every download
was also checked against the git blob SHA-1 of the pinned tree (recorded as
`git_blob_sha1`, not checked by the fetcher).

| group | source, pinned commit | licence | files | status |
|---|---|---|---|---|
| `jbig2dec` | [ArtifexSoftware/jbig2dec](https://github.com/ArtifexSoftware/jbig2dec) `27817ffbb6aa4ba9d3ef4601538c1f83a74de5b9` (2026-10-13) | AGPL-3.0-or-later (jbig2dec `LICENSE`) | 2: `annex-h.jbig2`, `LICENSE` | available |
| `jbig2dec-checksums` | same commit, `test_jbig2dec.py` | AGPL-3.0-or-later | 1 (+ 67 checksums copied into the manifest) | available |
| `artifex-tests` | [ArtifexSoftware/tests](https://github.com/ArtifexSoftware/tests) `f7d5087d3d6c236707842dcd428818c6cb8fb041` (2023-05-19), `jbig2/` and `README.txt` | **none stated** | 34 + 40 extracted ZIP members | available |
| `serenity` | [SerenityOS/serenity](https://github.com/SerenityOS/serenity) `5ed6498235ddb6ef5aef8a80a5f0d3863b70e0e5` (2026-12-15), `Tests/LibGfx/test-inputs/jbig2/` | BSD-2-Clause | 254 | available |
| `hayro-jbig2` | [LaurenzV/hayro](https://github.com/LaurenzV/hayro) `82b252bc7431a7ba9e196620ae2a278d33e8905d` (2026-12-15), `hayro-jbig2/tests/` | Apache-2.0 OR MIT (crate licence; assets carry no separate notice) | 216 | available |
| `t88-annex-k` | ITU-T T.88 (08/2018) Annex K attachment `T-REC-T.88-201808-I!!SOFT-ZST-E` | unknown (not read) | 0 | **unavailable** |

Totals: 507 downloaded files (12,742,144 bytes with the 40 extracted members; 9,578,162
bytes downloaded).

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

### `t88-annex-k` — T.88 Annex K conformance data (unavailable)

T.88 (08/2018) Annex K is "electronic conformance data and sample software", published as
the free ZIP `T-REC-T.88-201808-I!!SOFT-ZST-E` (about 7.9 MB) on
<https://www.itu.int/rec/T-REC-T.88-201808-I/en>. On 2026-12-16 both that page and the
download URL returned HTTP 403 from the sandbox's egress proxy ("Approval required for
www.itu.int:443"). The group is in the manifest with `status: unavailable`, the attempts,
and `files: []`; its **contents are not known** and are not listed. To complete it: fetch
the ZIP where the host is reachable (or have the human approve `www.itu.int`), list its
members with sizes and SHA-256 under the group, decide which are test data, read the
attachment's terms, and allow the ITU host in `ALLOWED_URL_PREFIXES` of
`scripts/fetch-corpus.py` (or mirror nothing and keep it a manual download).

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

Gaps, to be filled from the PDF corpus (task 0.8): no 300 dpi page and no stream with
separate globals (`/JBIG2Globals`) exist in the file-format sources above.

## Manifest format (`version: 1`)

Top level: `description`; `roles` (name → meaning); `groups` (name → group);
`benchmark` (`plan`, `description`, `files`: `{path, why, from_archive?}`).

A group: `description`, `plan` (Plan sections), `status` (`available` or `unavailable`),
`repository`, `commit`, `commit_date`, `url_prefix`, `licence` (`id`, `text`),
`redistributable_here` (always `false`), `files`; an unavailable group adds `attempts`
(`date`, `url`, `result`), `contents` and `todo`; `jbig2dec-checksums` adds `checksums` and
`checksum_constants`. New groups (e.g. `pdf_jbig2` of task 0.8) follow the same shape and
may add their own per-file fields.

A file entry:

| field | meaning |
|---|---|
| `path` | relative to `corpus/files/`: `<group>/<repository path>` |
| `url`, `commit` | raw URL at the pinned commit, and that commit |
| `sha256`, `size` | what the fetcher verifies |
| `git_blob_sha1` | blob id in the pinned tree (provenance; not checked by the fetcher) |
| `licence` | short licence id (`AGPL-3.0-or-later`, `none-stated`, `BSD-2-Clause`, `Apache-2.0 OR MIT`); details in the group's `licence.text` |
| `roles` | `conformance`, `lenient`, `malformed`, `memory-limit`, `reference-image`, `checksum`, `archive`, `stream-description`, `encoder-input`, `bench`, `fuzz-seed`, `doc`, `notice` |
| `pages` | page sizes (`width`, `height`; `null` = unknown height, striped) from the page information segments, read at manifest build time |
| `expect` | stated expected result (pages, sizes, reference, note) |
| `base_bitmap` | `artifex-tests` streams: the encoder's input bitmap |
| `jbig2dec` | `file_sha1`, `decoded_sha1` (`jbig2dec --hash`), `decoded_name` |
| `description` | `serenity` streams: the JSON they were generated from |
| `hayro` | `hayro-jbig2` streams: `test`, `mode`, `references`, `crop`, `memory_limit` |
| `bench` | why the file is in the benchmark set |
| `members` | archives: `name`, `size`, `sha256`, and either `extract_to` (+ `roles`, `pages`, `jbig2dec`, `bench`), `same_as` (identical to a fetched file), or `note` (not extracted, why) |

Fuzzing seeds (role `fuzz-seed`): `annex-h.jbig2` and the two ZIPs, which is what the OSS-Fuzz
project `jbig2dec` seeds from, plus hayro's malformed and memory-limit streams.

## Not included here

* pdfium_tests `third_party/jbig2` (SerenityOS's streams wrapped in PDFs), the pdf.js and
  PDFBox test PDFs, SerenityOS `Tests/LibPDF/jbig2-globals*.pdf`, and `t89-halftone.pdf`
  as a source of embedded streams: task 0.8 (`pdf_jbig2`).
* Generated streams (jbig2enc, the reference encoder): Plan §8.5, later phases.
