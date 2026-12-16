# lean-jbig2 — instructions for Claude

A formally verified, fast JBIG2 (ITU-T T.88) decoder in Lean 4. The design document is
[Plan.md](Plan.md); progress, tasks, gotchas and decisions live in [progress.md](progress.md)
(the ledger, maintained by `/next-wave`).

## Commands

| What | Command |
|---|---|
| Build (libraries `JBIG2`, `JBIG2Spec`, `JBIG2Encode`) | `lake build` |
| Build the test executable | `lake build tests` |
| Tests | `lake exe tests` (run from the repository root; default walks a fixed corpus sample, ~20 s) |
| Tests, full corpus (as CI) | `JBIG2_CORPUS=1 lake exe tests` (~3.5 min) |
| Guard: proof hygiene | `scripts/check-hygiene.sh` (after `lake build`; self-test: `python3 -I scripts/hygiene.py --self-test`) |
| Corpus fetch / verify | `python3 -I scripts/fetch-corpus.py` / `--check` |
| Single-file check | `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false <path/to/File.lean>` |

**The gate for every commit** is: `lake build && lake build tests && lake exe tests`, plus every
guard listed above that exists.

The single-file check compiles one file against the **already built** `.olean`s of its
imports. It does not write to `.lake/`, so it is safe to run in the shared checkout while
nothing else builds. `lake env lean` does not apply the lakefile's options, hence the two
`-D` flags. It exits 0 on `sorry` (a warning only): the hygiene guard is what catches that. A
new file importing another new, unbuilt file cannot be checked alone — concatenate them into
a scratch file, or say so in the report.

## Concurrent builds

**Concurrent builds in one checkout are NOT safe.** Only the orchestrator runs `lake build`,
`lake exe …` or any executable in the main checkout. A subagent in the shared checkout uses
only the single-file check. A subagent in its own git worktree may build and test freely
there. The project has no Lake dependencies, so a worktree builds from scratch; to save time
it may first copy `.lake/build/lib` and `.lake/build/ir` from the main checkout
(`cp -a <main>/.lake/build/{lib,ir} .lake/build/`), and it symlinks `corpus/files` from the
main checkout when it needs the corpus.

## Lean MCP server (`lean-lsp`, configured in `.mcp.json`)

It runs `lake serve` in the main checkout (`lean_build` is disabled). Use its read-only tools
(`lean_goal`, `lean_diagnostic_messages`, `lean_hover_info`, `lean_multi_attempt`,
`lean_run_code`, `lean_local_search`) only while no `lake build` runs in the main checkout.
In a worktree the server's project path still points at the main checkout, so worktree
subagents build and check with `lake` locally and use the MCP only for search and scratch
snippets.

**Every agent working on Lean code uses the Lean MCP tools as its primary proof loop** (load
them with ToolSearch `lean_` when they are deferred):

* **Shared checkout (`new` tasks):** develop proofs with `lean_goal`,
  `lean_diagnostic_messages`, `lean_multi_attempt` and `lean_hover_info` instead of repeated
  whole-file runs. Run the single-file check once at the end and quote it in the report.
* **Worktree (`wt` tasks):** build and check with `lake` locally; still use the MCP search
  tools and `lean_run_code`.
* **Finding lemmas:** search before proving a helper (`lean_local_search`; `exact?` via
  `lean_multi_attempt`). There is no Mathlib and no Batteries: a lemma that lives only there
  is not usable. In the sandbox, loogle/leansearch are blocked.
* If the `lean_*` tools are missing in a session, say so in the report and fall back to
  the single-file check; do not stop.

## Shared registries (subagents never edit these; report the lines to add)

* `JBIG2.lean`, `JBIG2Spec.lean`, `JBIG2Encode.lean` — umbrella imports of every module under
  `JBIG2/`, `JBIG2Spec/`, `JBIG2Encode/`.
* `Tests/Main.lean` — the `suites` list and its imports. Every module under `Tests/` belongs
  to lib `Tests` by glob, so new test modules need no lakefile line. A module that defines
  `main` (an exe root) is never imported by `Tests/Main.lean`.
* `lakefile.lean` — targets and options (new `lean_exe` lines are reported, not added).
* `scripts/axioms.lean` — the theorems whose axioms the guard checks.
* `corpus/manifest.json` — owned by the task that names it; others report entries to add.
* `progress.md` — the ledger (orchestrator only).

## Layout (Plan.md §12)

* `JBIG2/` — the decoder: pure and total.
* `JBIG2Spec/` — executable specifications and theorems; same rules as `JBIG2/`.
* `JBIG2Encode/` — reference encoder (tests and proofs only); same rules.
* `Tests/`, `Bench/`, `Fuzz/` — `IO` allowed, still no `sorry`; behind the `libraryOnly`
  switch of the lakefile (Plan.md §9).
* `scripts/` — guards, corpus fetch, differential and benchmark scripts.
* `corpus/manifest.json` is committed; downloaded files go to `corpus/files/` (git-ignored).
* `docs/` — the T.88 edition and scope, corpus, deviations, performance, API, verification.

## Integrity rules (Plan.md §3; they hold after every wave)

1. **No `IO`, no `partial`, no `unsafe`, no `panic!`, no `!` indexing (`get!`, `xs[i]!`),
   no `sorry`** in `JBIG2/`, `JBIG2Spec/` and `JBIG2Encode/`. No
   `sorry`, `axiom` or `native_decide` anywhere. Top-level theorems depend only on
   `propext`, `Classical.choice`, `Quot.sound`; list every non-private theorem of `JBIG2/`
   and `JBIG2Spec/` in `scripts/axioms.lean`.
2. Every loop is structurally recursive or carries a measure/fuel justified by the input size
   or a `Limits` field. Never `partial def`.
3. Every size and count the stream declares is checked against `JBIG2.Limits` before anything
   is allocated; counts are added and multiplied in unbounded `Nat`, then checked. Excess
   returns `Error.limitExceeded`.
4. Spec first: for each stage write the spec in `JBIG2Spec/`, the implementation in `JBIG2/`,
   then the equivalence theorem (Plan.md §5.1). Theorem IDs (S1–S6, C1–C12) follow Plan.md §4.
5. **The fast decoder accepts exactly what the specification accepts**: no input that the
   specification decodes may be refused by the implementation as `unsupported`. Choose
   widths so that everything `Limits` admits fits (Plan.md §5.4).
6. **Errors are data, not prose**: an `Error` carries a kind, a stage, an offset and at most
   a few numbers. Never build a string from stream contents in `JBIG2/`.

A requirement or theorem that cannot be met as stated is never weakened silently: record the
obstacle in the ledger and split the task.

## Conventions

* Toolchain `leanprover/lean4:v4.36.0`, **no Lake dependencies** (no Mathlib, no Batteries);
  changing either needs a ledger Decisions entry. `autoImplicit = false`,
  `relaxedAutoImplicit = false`.
* **No floating point** anywhere in the decoder (the halftone grid is 8.8 fixed point).
* Hot code uses `UInt8`/`UInt16`/`UInt32`/`UInt64` and `ByteArray`-backed buffers; compiled
  `<<<` and `^` on `Nat` call GMP (Plan.md §6).
* Every public `def`/`structure`/`theorem` gets a docstring; each file starts with a `/-! -/`
  module doc citing the Plan.md section and the T.88 clause or annex it implements (clause
  numbers of T.88 08/2018; see `docs/standard.md`).
* Tests: suites in `Tests/*.lean` exposing `run : IO Nat` (number of failures), registered in
  `Tests/Main.lean`. Keep default sizes small (the whole `lake exe tests` under a minute);
  large runs go behind environment variables. Corpus-backed suites skip when `corpus/files`
  is absent.
* Python scripts use only the standard library, run with `python3 -I`, and skip cleanly when
  an external tool (`jbig2dec`, `pdfimages`, `qpdf`, `jbig2`) is missing. Downloaded files are
  verified by SHA-256; never run an interpreter from inside a downloaded directory.
* Reusable lessons go into the ledger's Gotchas; design changes into its Decisions (and into
  Plan.md only with the human's agreement).

## Attribution

Commits end with `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>` (or the line the
session gives); PR bodies end with
`🤖 Generated with [Claude Code](https://claude.com/claude-code)`.
