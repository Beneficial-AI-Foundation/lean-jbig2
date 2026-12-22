import Lake

open Lake DSL

/-!
# lean-jbig2 build configuration

No Lake dependencies by rule (Plan.md §10): safe-pdf depends on this library and must not
inherit anything transitive. `autoImplicit` and `relaxedAutoImplicit` are off for every
library.

Consumers build with `-R -KlibraryOnly=true` (or `libraryOnly := "true"` in their `require`
configuration), which omits the `Tests`, `Bench` and `Fuzz` globs and the executables so that
the consumer's own modules of the same names are not claimed (Plan.md §9).
-/

package jbig2 where
  version := v!"0.1.0"
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

/-- The decoder (Plan.md §3): pure, total, no `IO`. -/
@[default_target]
lean_lib JBIG2 where
  roots := #[`JBIG2]

/-- Executable specifications and theorems (Plan.md §5.1). -/
@[default_target]
lean_lib JBIG2Spec where
  roots := #[`JBIG2Spec]

/-- Reference encoder, for tests and proofs only (Plan.md §5.3). -/
@[default_target]
lean_lib JBIG2Encode where
  roots := #[`JBIG2Encode]

-- Consumer packages can use common module names such as Tests.Main themselves.
-- Keep the standalone targets by default and omit their module globs in library mode.
meta if get_config? libraryOnly != some "true" then do
  /-- Test suites: every module under `Tests/` (new modules need no lakefile line). -/
  lean_lib Tests where
    globs := #[.submodules `Tests]

  /-- The test runner: `lake exe tests`. -/
  lean_exe tests where
    root := `Tests.Main

  /-- Segment dump (JSON lines, `docs/segment-dump.md`; task 1.8a), compared with the
  independent `scripts/walk-segments.py` by `scripts/diff-segments.py`:
  `lake exe segment-dump [--validate] [--embedded] <file> [globals]`. Not a default target. -/
  lean_exe «segment-dump» where
    root := `Tests.SegmentDumpMain

  /-- Page dump (task 3.10): `lake exe page-dump <file> <outprefix>` or `--hash <file>`;
  compared with jbig2dec by `scripts/diff-pages.py`. Not a default target. -/
  lean_exe «page-dump» where
    root := `Tests.PageDump

  /-- Benchmarks: every module under `Bench/` (not a default target). -/
  lean_lib Bench where
    globs := #[.submodules `Bench]

  /-- MQ and integer decoder throughput benchmark (task 2.9): `lake exe bench-mq`. Not a
  default target. -/
  lean_exe «bench-mq» where
    root := `Bench.MQ

  lean_exe bench where
    root := `Bench.Decode

  /-- Fuzz library: every module under `Fuzz/` (not a default target). -/
  lean_lib Fuzz where
    globs := #[.submodules `Fuzz]

  /-- Local decoder mutation worker, orchestrated by scripts/fuzz.sh. -/
  lean_exe fuzz where
    root := `Fuzz.Main
