# lean-jbig2

A formally verified, fast JBIG2 (ITU-T T.88) decoder in Lean 4, for bi-level images in files
and in PDF `/JBIG2Decode` streams.

Work in progress. The design is in [Plan.md](Plan.md) and the state of the work in
[progress.md](progress.md). What is proved and what is tested will be described in
`docs/verification.md` once the proofs exist (Plan.md §4).

## Building

```
lake build                # libraries JBIG2, JBIG2Spec, JBIG2Encode
lake build tests && lake exe tests
```

Toolchain `leanprover/lean4:v4.36.0`; no Lake dependencies.

## License

The project uses the [MIT License](LICENSE). Test streams and other corpus files are not part of this repository: they
are fetched by SHA-256 under their own terms.
