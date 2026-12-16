# lean-jbig2

A verified Lean 4 decoder for bilevel JBIG2 images (ITU-T T.88, 08/2018).
It reads sequential and random-access files and PDF `/JBIG2Decode` image
streams with optional `/JBIG2Globals`. See the [decoder API](docs/api.md)
for a Lean example, page selection, sample conversion and error handling.

For a Lake dependency, use the [tested revision and `libraryOnly` configuration](docs/api.md#decoder-api-for-pdf-consumers) and import `JBIG2.Image`.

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
