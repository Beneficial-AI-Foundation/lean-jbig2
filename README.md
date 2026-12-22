# lean-jbig2

A verified Lean 4 decoder for bilevel JBIG2 images (ITU-T T.88, 08/2018).
It reads sequential and random-access files and PDF `/JBIG2Decode` image
streams with optional `/JBIG2Globals`. See the [decoder API](docs/api.md)
for a Lean example, page selection, sample conversion and error handling.

For a Lake dependency, use the [tested revision and `libraryOnly` configuration](docs/api.md#decoder-api-for-pdf-consumers) and import `JBIG2.Image`.

## PDF integration

[LeanPDF #32](https://github.com/Beneficial-AI-Foundation/leanpdf/pull/32)
uses this decoder inside its confined worker. At 72 dpi, all **157 required
placements** passed the existing per-crop tolerance, including 102 exact
RGB matches. No required crop was blank or a placeholder. All five
negative controls rendered opaque white.

The [report](https://github.com/Beneficial-AI-Foundation/leanpdf/blob/a5dc496223cbf89578e50a5337c5a8de30401878/SRC/TEST/differential/jbig2/report.json)
covers the original PDFs. The [inventory](https://github.com/Beneficial-AI-Foundation/leanpdf/blob/a5dc496223cbf89578e50a5337c5a8de30401878/SRC/TEST/differential/jbig2/inventory.json)
also records an unused image and a malformed filter chain outside the score.
See the [reproduction guide](https://github.com/Beneficial-AI-Foundation/leanpdf/blob/4785c63c0146d7bb42ac960c4b3de8f3e651f34f/SRC/DOC/jbig2-pages.md)
for the pinned worker, reference choices, tolerance and measured results.

## Verification

For any input bytes, options and limits, Lean proves that the production
decoder and executable specification return the same page metadata and
visible pixels or the same complete error. Both reference page encoders
round-trip through strict decoding whenever encoding succeeds at the same
limits.

The [verification guide](docs/verification.md) explains the theorems,
assumptions and reproducible checks. The [T.88 audit](docs/spec-audit.md)
compares the specification with the published standard. The
[resource bounds](docs/resources.md) cover logical work, allocation
requests and packed payloads. Applications still need process memory and
time budgets.

## Speed and hardening

All 17 [single-thread decoder medians](docs/performance.md#m10-verification-at-6aac39a)
met the 2× target against jbig2dec 0.20. The separate whole-process
comparison missed on Annex H. The [mutation campaign](docs/fuzzing.md)
covers 244,000 cases. Linux CI runs a seeded smoke test and
[rechecks the libraries with lean4lean](docs/verification.md#independent-kernel-replay).

## Building

Use `leanprover/lean4:v4.36.0`. There are no Lake package dependencies.

```sh
lake build
lake build tests && lake exe tests
scripts/check-hygiene.sh
```

[Corpus tests](docs/corpus.md) require separately fetched data. See
[reader comparisons](docs/deviations-from-spec.md) for known differences,
[Plan.md](Plan.md) for the design and [progress.md](progress.md) for status.

## License

The project uses the [MIT License](LICENSE). Test streams and other corpus
files are fetched separately under their own terms and verified by SHA-256.
