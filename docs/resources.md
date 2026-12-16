# Decoder resource bounds (S3)

The [public resource theorems](../JBIG2Spec/Resources.lean) cover the production
decoders for arbitrary bytes, options and limits, including zero limits and
malformed inputs. They answer three questions.

* **What can a call return?** A successful file decode returns at most
  `maxPages` pages with distinct numbers. Their packed bitmap sizes sum to at
  most `maxDecodedBytes`. A successful embedded decode returns one page,
  requires `maxPages ≥ 1` and obeys the same byte limit.
* **What can remain live between segments?** Open page buffers count against
  both the retained and decoded byte limits. These bounds hold along a
  reached prefix even when a later segment fails.
* **How much work and allocation can a decode request?** The proof bounds a
  trace of logical operations and allocation requests through the first error
  or final result. The bound depends only on `Limits` and the input length.
  It can be much larger than any one limit.

For a caller choosing [limits](../JBIG2/Limits.lean), the first two guarantees
are in packed bytes. The third uses mixed units. A process memory or time
budget needs separate enforcement.

### Choosing limits

Pass a `Limits` value to either decoder. `Limits.default` and the smaller
`Limits.tight` test settings are examples. Choose values appropriate for
the caller's input and output budgets. In particular, restricting the final
page selection leaves the parser and graph checks in place.

| Quantity | Fields |
| --- | --- |
| Page and region dimensions | `maxPageSide`, `maxPageArea` |
| Graph, including globals | `maxPages`, `maxSegments`, `maxReferredSegments` per segment |
| New and exported symbols per dictionary, available symbols including imports, symbol dimensions | `maxSymbolsPerDict`, `maxSymbolsTotal`, `maxSymbolSide` |
| Text instances, patterns, halftone grid cells, user Huffman lines | `maxTextInstances`, `maxPatterns`, `maxGridCells`, `maxHuffmanLines` |
| Live payload and decoded output | `maxRetainedBytes`, `maxDecodedBytes` |
| Segment work checks | `maxWork`, `workBase`, `workPerByte` |

## Packed bytes and live data

Each bitmap row starts on a byte boundary. For width `w` and height `h`,
the [bitmap bounds](../JBIG2Spec/Resources/Bitmap.lean) use natural-number
division, rounded down.

```text
packed(w,h) = ((w + 7) / 8) × h
maxPacked L = min(L.maxPageArea, (L.maxPageArea + 7 × L.maxPageSide) / 8)
```

The second formula bounds the first when both sides fit `maxPageSide` and
their product fits `maxPageArea`. A 9 × 3 bitmap takes six bytes, even though
27 bits would fit in four bytes without row padding. Each returned page also
satisfies [EmittedOK](../JBIG2Spec/Resources/State.lean). Its width matches
the page information. A known height matches exactly. An unknown height
requires a striped page and a positive final height.

At every reached boundary, `WalkSafety.live` proves both inequalities below.
The sums use the actual entries of the [store](../JBIG2Spec/Resources/Store.lean),
[open page map](../JBIG2Spec/Resources/Buffers.lean) and emitted page array.

```text
storeBytes st        + bufferBytes st ≤ L.maxRetainedBytes
pageBytes st.pages   + bufferBytes st ≤ L.maxDecodedBytes
```

[Stored.bytes](../JBIG2/Decode.lean) counts packed intermediate regions,
patterns, exported symbols and retained dictionary contexts. Shared symbols
can be counted again when re-exported. Code tables contribute zero to this
sum. Their number and sizes have separate bounds. The same open buffers
appear in both inequalities, so adding the two left sides counts them twice.

The order of operations matters.

1. A store insertion that keeps a result checks the old retained charge plus
   the new result and all open buffers before inserting. A page may also
   open or grow during a step. On a successful continuation,
   `WalkSafety.before_release` bounds the store alone by `maxRetainedBytes`
   and the emitted pages plus buffers by `maxDecodedBytes`.
2. The [walk](../JBIG2Spec/Resources/Walk.lean) releases references and then
   checks the combined retained charge. A skipped node still runs the release
   policy and can only decrease that charge. An early stop leaves the incoming
   state unchanged. With `graph.deadRefs`, referred results are kept across
   that release, which can raise the required limit.
3. Closing a page moves its output into the emitted total. Finalization can
   crop a buffer. [decodeStructure_output](../JBIG2Spec/Resources/Structure.lean)
   bounds returned bytes by the emitted and open bytes at walk exit.

For example, a 1 × 1 page and a 17 × 2 page need seven decoded bytes in
total. The [retention tests](../Tests/Decode.lean) need seven retained bytes
when both are open, but only six when the first closes before the second
opens. The tests compare the exact limit and one byte below it. One text
fixture needs 12 retained bytes when the dictionary is released and 18
when it stays live.

## Guards and errors

An entered `L.check kind request stage offset` accepts equality. Above
`L.get kind`, [s3_guard](../JBIG2Spec/Resources.lean) proves that the
continuation is bypassed and the result is
`Error.limitExceeded kind stage offset request (L.get kind)`.
The [error fields](../JBIG2/Error.lean) carry the request in `a` and the
bound in `b`. An earlier parse, graph or segment error can prevent a later
check from running.

For a dispatched segment with `d` data bytes, `Limits.forSegment` changes
only the work field. [segment_work](../JBIG2Spec/Resources/Bitmap.lean)
proves the effective scalar work check uses

```text
min(L.maxWork, L.workBase + d × L.workPerByte)
```

For example, a base of 100, rate of 4 and absolute cap of 200 allow 140
units at 10 bytes and 200 units at 30 bytes. The [halftone check](../JBIG2/Halftone.lean)
requests `gridWidth × gridHeight × (1 + ceilLog2(patternCount) + patternWidth × patternHeight)`.
The [symbol dictionary](../JBIG2/SymbolDict.lean) checks the cumulative
area of new symbols, including the current one. Its empty height classes
and export runs have separate structural bounds and can also report
`.work` with that structural bound in `b`. There is no running deduction
of every decoder operation from `maxWork`.

`WalkSafety.step_error` propagates a reached, selected step's error unchanged.
For a continued step, `WalkSafety.payload_excess` proves that actual stored
and buffered bytes over the retained limit after release force a public
`.limitExceeded .retainedBytes` error at stage `.page`, at the segment data
start. The request is the checked ledger total, which can overestimate the
payload sum. In the one-pixel file fixture the offset is 24, the request is
1 and the failing limit is 0. These bounds apply through errors even when
there is no returned page.

## Whole-call proof bounds

Import [JBIG2Spec.Resources](../JBIG2Spec/Resources.lean). In namespace
`JBIG2.Resources`, the first conjunct of each theorem is a
[StageBound](../JBIG2Spec/Resources/Step.lean).

| Theorem | Trace | Cap | Success predicate |
| --- | --- | --- | --- |
| `s3_decodeFile` | `meterDecodeFile` | `fileCap L B` | [OutputOK](../JBIG2Spec/Resources/Order.lean) |
| `s3_decodeEmbedded` | `meterDecodeEmbedded` | `embeddedCap L B` | `EmbeddedOutputOK` |

For a file, `B` is the file length in bytes. For embedded input, add the
main and globals lengths, using zero for absent globals. For either trace
`m`, the fields of the proof give

* `eq` — `m.out` equals the production call, including every error field.
* `cost` — `m.work + m.alloc ≤ cap` for every outcome.
  `StageBound.resources` gives each inequality separately.
* `post` — every successful result satisfies the listed predicate.

The second conjunct gives `WalkSafety` when parsing, validation and selection
succeed. The embedded call uses the selected page number `k` with
`pages := .only k`. The corresponding lower-level `mStructure_bound` assumes
[PrefixOK](../JBIG2Spec/Resources/Prefix.lean) and an input length upper
bound. The public theorems discharge these assumptions internally.

### How to read the formulas

Let `N = L.maxSegments`, `P = L.maxPages` and `R = L.maxReferredSegments`.
The following equations expand the top levels of the Lean definitions.
The decoder does not evaluate these proof caps. A sum can include the
worst case for a stage that a particular run never enters.

```text
fileCap L B       = decodePrefixCap L B + structureCap L B
embeddedCap L B   = fileCap L B + 2 × P + 1
decodePrefixCap L B
  = graphCap L B + 7 × P + 1 + P
structureCap L B
  = walkGraphBudget L B + emitAllCap L N + orderCap L
walkGraphBudget L B
  = 2 × N + N × (1 + controlStepBudget L N B + walkReleaseBudget L) + 1
walkReleaseBudget L
  = 1 + R × (5 + R + storedBudget L) + 1 + R
storedBudget L    = 1 + max(L.maxSymbolsTotal, L.maxPatterns)
emitAllCap L N    = emitAllWork L N + emitAllSlots N
                    + min(L.maxDecodedBytes, L.maxRetainedBytes)
orderCap L        = 7 × P + (N + P) × (1 + N) + N + 6 × P
```

* **Prefix.** The private `graphCap` in [Prefix](../JBIG2Spec/Resources/Prefix.lean)
  adds [parser](../JBIG2Spec/Resources/Parse.lean) work and cells,
  [segment ordering](../JBIG2Spec/Resources/Sort.lean) work and cells,
  [graph](../JBIG2Spec/Resources/Graph.lean) scan work and cells, and
  `5 × N + graphInserts L`. The graph scan allows a full table scan per
  lookup or insertion. Selection includes a page-number projection.
* **Walk.** Converting the node array to a list costs up to `N` operations
  and `N` cells even if the first node fails. A node pays for page selection
  and the stages reached. [Release](../JBIG2Spec/Resources/Store.lean)
  includes retention-bit traversal and the cost of counting payloads.
* **Dispatch.** [controlStepBudget](../JBIG2Spec/Resources/Control.lean)
  is three plus the maximum of
  `controlBodyCap B (L.forSegment d) i d` over `0 ≤ d ≤ B` and `0 ≤ i ≤ N`.
  The body takes the maximum over segment families. Halftones also maximize
  over reader endpoints through `B`. These finite maxima avoid a
  monotonicity assumption on individual formulas.
* **Finish.** [Emission](../JBIG2Spec/Resources/Emit.lean) charges sorting
  and finalization, including copies from open buffers. [Ordering](../JBIG2Spec/Resources/Order.lean)
  uses the validated page numbers. The embedded addition covers a final
  list conversion and dispatch, including the empty-output error.

For example, at `N = 4` and `P = 2`, `orderCap` is
`14 + 6 × 5 + 4 + 12 = 60`. The embedded addition is five units.
These are allowances for components of the proof, independent of how
many pages the call actually returns.

### Intermediate allocations and scope

The meters count operations such as decisions, bit reads, loop steps,
row copies and map operations. Allocation charges include packed and
context bytes and logical list cells and array slots. For example,

* [Generic decoding](../JBIG2Spec/Resources/StepBitmap.lean) uses
  `genericCap L d = genericSegmentWork L d + 44 + maxPacked L + 65536`.
  The last term allows the generic probability contexts.
* One [retained symbol dictionary](../JBIG2Spec/Resources/Dictionary.lean)
  has a payload bound `maxSymbolsPerDict × maxPacked L + 65536 + 8192`,
  allowing both generic and refinement context blocks.
  [MQ](../JBIG2Spec/Resources/MQ.lean) separately bounds the arithmetic
  integer context layouts using symbol counts and code lengths.
* [User Huffman tables](../JBIG2/Huffman.lean) have a line budget
  `maxHuffmanLines`. The [fast lookup](../JBIG2Spec/Resources/HuffFast.lean)
  uses at most 12 prefix bits, hence at most 4096 primary entries. Its
  meter also covers the fallback search. [Symbol codes](../JBIG2Spec/Resources/SymbolCodes.lean)
  have their own bounds derived from the symbol count.

These are cumulative logical charges and payload bounds. They exclude the
supplied buffers, shared fixed tables, object headers, capacity rounding,
native stack and the machine cost of arithmetic. A logical slot has no
assumed size in bytes. The proofs give neither a peak process footprint nor
a wall-clock deadline. See also [totality](totality.md) for the distinction
between termination in Lean and execution on a particular machine.
