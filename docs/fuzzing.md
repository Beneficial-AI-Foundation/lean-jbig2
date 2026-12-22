# Decoder hardening and the M11 campaign

On 2026-12-22, **244,000 mutations completed in 3,709.43 worker CPU-seconds**
with no crash, timeout, observed limit escape or specification disagreement.
The target was at least one CPU-hour. Plan §7 leaves the duration open.
The [per-seed results](fuzz-results.json) include the manifest and binary
digests, coverage counters and exact CPU measurements.

## What ran

The [driver](../scripts/fuzz.py) alternates generated generic pages, Annex H/K,
embedded images with their globals, standalone corpus files and generated
symbol pages. Every shard visited all 549 source entries. The two encoders
provided another 97,600 inputs. Mutations include insertion, deletion,
truncation, increment, inversion and bit flips, including changes to globals.
The campaign used the [compiled Lean worker](../Fuzz/Main.lean) at
`2c7cdf436f97cebae533671e434ee6f2f8eccfd0`. The binary at `69cac37` had
the same SHA-256. The worker calls the local decoder directly. It does
not send mutations to external readers.

Every case used one of the strict and raw tolerant presets, with all three
budgets below. Production checks cover output dimensions, page counts,
packed sizes, decoded bytes and reported limit violations. A refusal is a
normal decoder outcome. The worker also checks the complete diagnostic
or all visible pixels and metadata against the Lean specification.

| Budget | Accepted | Limit error | Other rejection | Compared to spec |
|---|---:|---:|---:|---:|
| Small | 22,825 | 94,720 | 126,455 | 244,000 |
| Tight | 56,618 | 26,163 | 161,219 | 149,280 |
| Default | 64,170 | 10,593 | 169,237 | 149,280 |

There were **542,560** specification comparisons. If a case hit the small
budget, the two larger runs still checked production bounds but omitted
the specification's potentially large pixel lists. For 106,720 cases with
at most 160 bytes including globals, the worker also replayed the small
budget's S3 work and allocation trace and checked the result and cap.
These observations complement the [resource proofs](resources.md).

The 490 cases over one second of wall time all completed before the
120-second timeout. The slowest, seed 8804 at index 21683, took 30.09 s
during the parallel run. It mutates a large Serenity symbol dictionary.
A separate replay took 19.27 s, hit both smaller budgets and succeeded
under default limits. Use process time and memory budgets in addition
to decoder limits. These measurements do not establish worst-case latency.

The accompanying [24 deterministic regression cases](../Tests/adversarial/README.md)
cover all of Plan §8.9. They assert exact errors or complete expected
rasters against both Lean decoders. Recovery and strict-first retry have
separate [recovery](../Tests/Recovery.lean) and [leniency](../Tests/Lenient.lean)
suites.

## Reproduction

Follow the [corpus instructions](corpus.md) and run the following at the
repository root. The scripts verify selected source digests. The same
seed and index reproduce the input on the recorded revision and manifest.

```sh
python3 -I scripts/fetch-corpus.py --check
python3 -I scripts/extract-pdf-jbig2.py --manifest
lake build fuzz
scripts/fuzz.sh --seed 88 --start 0 --count 25
scripts/fuzz.sh --seed 8804 --start 21683 --count 1 --verbose
```

To repeat the exact case set on Unix, use the six ranges below. The
original run executed shards concurrently in batches of 1,000, stopping
each after at least 605 measured CPU-seconds. A serial replay visits the
same inputs. Timing varies with the machine and load.

```sh
set -e
export LEAN_NUM_THREADS=1
for pair in 8801:41000 8802:39000 8803:42000 8804:41000 8805:41000 8806:40000
do
  scripts/fuzz.sh --seed "${pair%:*}" --start 0 --count "${pair#*:}" --measure-cpu
done
```

The CPU total sums the user and system CPU time of the reaped child
processes via `getrusage(RUSAGE_CHILDREN)`. It includes worker startup,
case generation, decoding and verification. It excludes the Python
controller, builds, concurrent tests and time waiting for a CPU. A failed
worker, inconsistent result or timeout fails the run and prints a
single-case replay command.
