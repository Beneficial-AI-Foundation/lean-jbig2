# S2 · Totality of the decoder

For every value of `Limits` and `DecodeOptions`, every finite `ByteArray` and
every optional globals buffer, the Lean definitions in
[`JBIG2/Decode.lean`](../JBIG2/Decode.lean),
[`JBIG2/Parallel.lean`](../JBIG2/Parallel.lean),
[`JBIG2/Recovery.lean`](../JBIG2/Recovery.lean) and
[`JBIG2/Lenient.lean`](../JBIG2/Lenient.lean) give total functions.

| Public entry point | Result |
|---|---|
| `JBIG2.decodeFile` | `Except Error (Array Page)` |
| `JBIG2.decodeFileLenient` | `Except Error (Array Page)` |
| `JBIG2.decodeEmbeddedLenient` | `Except Error Page` |
| `JBIG2.decodeFileParallel` | `Except Error (Array Page)` |
| `JBIG2.decodeFileRecovering` | `Except Error (Recovered L (Array Page))` |
| `JBIG2.decodeEmbeddedRecovering` | `Except Error (Recovered L Page)` |
| `JBIG2.decodeEmbedded` | `Except Error Page` |

This includes malformed files, truncated segments, all page selections and
all combinations of tolerances. No well-formedness or size hypothesis is
required for termination. A returned error is an ordinary result. S2 concerns
termination in Lean's logic. Correctness of the result (C11), bounds on work
and allocation (S3) and successful execution on a particular machine are
separate questions.

## Why this holds for every input

Lean checks recursion when building the definitions. Structural recursion
elaborates to recursors, and well-founded recursion needs a proof of decrease.
The kernel checks the resulting terms. For example,

* `readOrganised` supplies the remaining byte count plus one as fuel to
  `seqLoop` and `headerLoop`. Each recursive call consumes a unit even if
  the stream misrepresents its lengths. `dataLoop` consumes the header list.
* `Control.walkWith` consumes the node list. Both public entry points select
  `Control.fast`, so checking their dependencies also reaches the stage
  implementations supplied through the record.
* `Mmr.readRun` decreases a natural number even when every code asks for
  more input. Exhaustion returns an error. `Refine.contextList` consumes
  two lists of offsets in order, with a well-founded decrease.

The termination evidence resides in the definitions and their dependencies.
A theorem stating that some result equals a call would follow immediately
by reflexivity, even for an opaque constant. The audit instead checks the
declarations actually used by each entry point, including hidden helpers.
It relies on Lean's build and kernel checks, without rerunning termination
inference on source text.

## Running the audit

From the repository root, use the pinned toolchain and freshly built imports.

```sh
lake build
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false scripts/closure.lean
```

[`scripts/closure.lean`](../scripts/closure.lean) runs during elaboration and
raises a Lean error on failure. Look for a final `closure: OK` line. The
initial Lean 4.36.0 run visited 6,118 distinct declarations, including 1,850
from the project. The counts are diagnostic and can change with the code.

1. All roots must be definitions from the decoder. Lean's `collectAxioms`
   reports `propext`, `Classical.choice` and `Quot.sound` for each. Only
   those three are allowed. The separate
   [axiom registry](../scripts/axioms.lean) also checks all entry points.
2. The worklist visits the union of their logical dependencies in the
   checked environment. It follows types, values including theorem proofs
   and opaque bodies, inductive constructors and recursor rules. It checks
   every encountered axiom directly, including those in imported modules.
   Each declaration enters the queue at most once. Missing imports, unknown
   modules and unfinished traversal cause failure.
3. Any declaration marked unsafe or partial fails. The audit also rejects
   `Lean.Order.fix` and `Lean.Order.lfp_monotone`, which can encode fixed
   points without a termination proof for evaluation. The only permitted
   opaque constants are `Lean.opaqueId` in proof dependencies,
   `System.Platform.getNumBits` for machine word width and
   `String.Internal.append` in panic message construction.
4. The script checks for I/O, floating point, tracing, unsafe names and
   unchecked indexing alongside the separate project source scan.
   Project declarations marked noncomputable or external fail. Compiler
   substitutions are restricted as described below.

### Why the logical closure includes panic support

`GetElem?` bundles three operations. Using `xs[i]?` brings the full list
or array instance into the graph, including its unused `getElem!` field.
`LawfulGetElem` also mentions that field in laws. Following every body
therefore reaches `List.get!Internal` and ultimately `panicCore`.

The script lists ten exact standard-library dependency pairs in
`supportEdges`. It checks **each incoming edge**, even for a previously
visited target. A new edge from a decoder to a panic or bang operation fails.
The audit also rejects direct kernel projections of the third field outside
the projection constant and rejects `GetElem?.rec`. Three `#guard` cases
check the distinction between optional indexing and forbidden calls. These
checks concern syntactic dependencies. They do not model runtime control flow.

## Trust boundary

* S2 assumes the pinned Lean kernel and its type theory with the three
  stated axioms, plus authentic build inputs and imported artifacts.
  The executable audit additionally trusts Lean's environment, expression
  traversal and attribute APIs. It classifies modules by their root names
  in this dependency-free package. It cannot authenticate a substituted
  toolchain or a tampered build cache.
* Native execution relies on the compiler, runtime, platform and standard
  library implementations. The initial logical closure included 130
  declarations marked `extern`, 22 with `implemented_by` and 23 with
  `csimp` replacements. Examples include primitive byte-array operations,
  the optimized array fold and list transformations. The audit inspects
  these attributes but does not recursively certify the replacement machine
  code. Project substitutions are rejected except for Lean's generated
  `ctorIdx` implementation for inductives. Standard-library substitutions
  and compiler simplification rules are trusted toolchain infrastructure.
* A total Lean function can still exhaust native stack, heap or time.
  In particular, caller-chosen limits can be much larger than a host can
  support. The audit establishes no operating-system availability guarantee.
