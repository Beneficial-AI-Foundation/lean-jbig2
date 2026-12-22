"""Mutation tests on this checkout's compiled Lean decoder (Plan §8.8).

Build with `lake build fuzz`, fetch the corpus and extract the PDF streams as
in CI. Use `scripts/fuzz.sh --seed 88 --start 0 --count 20` for a smoke test.
A failure prints the one-case replay command. On a fixed revision and
manifest, seed and index alone determine the sample, irrespective of sharding.
The driver never passes mutations to external decoders.
"""

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
BIN = ROOT / ".lake/build/bin/fuzz"
FILES = ROOT / "corpus/files"
PRESETS = ("small", "tight", "default")


def entries(items):
    """Follow the same nested archive members as the corpus fetcher."""
    for item in items:
        path = item.get("path") or item.get("extract_to")
        if path:
            yield path, item
        yield from entries(item.get("members", []))


def corpus():
    """Use pinned paths and hashes, never the current directory contents."""
    groups = json.loads((ROOT / "corpus/manifest.json").read_bytes())["groups"]
    files, annex, embedded, hashes = [], [], [], {}
    for group, info in groups.items():
        for path, item in entries(info["files"]):
            hashes[path] = item["sha256"]
            if "embedded-stream" in item.get("roles", []):
                embedded.append((path, item.get("globals")))
            elif path.endswith((".jb2", ".jbig2")):
                dest = annex if group in ("t88-annex-k", "jbig2dec") else files
                dest.append(path)
            for image in (item.get("jbig2_extract") or {}).get("images", []):
                stream, g = image["stream"], image.get("globals")
                hashes[stream["path"]] = stream["sha256"]
                if g:
                    hashes[g["path"]] = g["sha256"]
                embedded.append((stream["path"], g and g["path"]))
    return sorted(files), sorted(annex), sorted(embedded), hashes


def select(seed, index, files, annex, embedded):
    # Each block samples both encoders, Annex H/K, a standalone corpus file,
    # and an embedded stream with its own optional globals.
    block, slot = divmod(index, 5)
    n = block + seed
    if slot == 0:
        return ["generic"]
    if slot == 1:
        return ["file", annex[n % len(annex)]]
    if slot == 2:
        path, g = embedded[n % len(embedded)]
        return ["embedded", path, g] if g else ["embedded", path]
    if slot == 3:
        return ["file", files[n % len(files)]]
    return ["symbols"]


def case(args, index, inputs, hashes, checked):
    cmd = [BIN, str(args.seed), str(index), inputs[0]]
    for path in inputs[1:]:
        if path not in checked:
            if hashlib.sha256((FILES / path).read_bytes()).hexdigest() != hashes[path]:
                raise ValueError(f"wrong corpus hash for {path}")
            checked.add(path)
        cmd.append(FILES / path)
    start = time.monotonic_ns()
    result = subprocess.run(cmd, capture_output=True, text=True, timeout=args.timeout)
    ms = (time.monotonic_ns() - start) / 1e6
    if result.returncode or result.stderr:
        raise ValueError(f"worker exit {result.returncode} {result.stderr.strip()}")
    op, form, policy, meter, *states = result.stdout.split()
    if (meter not in ("trace", "bounds") or len(states) != len(PRESETS)
            or set(states) - {"accepted", "rejected", "limited"}):
        raise ValueError(f"invalid response {result.stdout!r}")
    return op, form, policy, meter, states, ms


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=int, default=88)
    parser.add_argument("--start", type=int, default=0, help="first case index")
    parser.add_argument("--count", type=int, default=20, help="number of cases")
    parser.add_argument("--timeout", type=int, default=120, help="seconds per case")
    parser.add_argument("--slow-ms", type=int, default=1000, help="report slow cases on stderr")
    parser.add_argument("--measure-cpu", action="store_true",
                        help="report user and system seconds consumed by worker processes (Unix)")
    parser.add_argument("--verbose", action="store_true", help="log each case on stderr")
    args = parser.parse_args()
    if not (0 <= args.seed < 2**64 and 0 <= args.start < args.start + args.count <= 2**64):
        parser.error("seed and indices must fit UInt64, count must be positive")
    if args.timeout < 1 or args.slow_ms < 1:
        parser.error("timeout and slow-ms must be positive")
    if not BIN.is_file():
        parser.error("run lake build fuzz first")
    files, annex, embedded, hashes = corpus()
    if not files or not annex or not embedded:
        parser.error("missing corpus seed group")
    checked = set()
    counts = {name: Counter() for name in ("sources", "mutations", "formats", "options",
                                           "comparisons", "resources", *PRESETS)}
    timing = {}
    if args.measure_cpu:
        import resource
        before = resource.getrusage(resource.RUSAGE_CHILDREN)
    slow = 0
    for index in range(args.start, args.start + args.count):
        inputs = select(args.seed, index, files, annex, embedded)
        context = f"seed={args.seed} index={index} {' '.join(inputs)}"
        try:
            op, form, policy, meter, states, ms = case(args, index, inputs, hashes, checked)
        except (OSError, ValueError, subprocess.TimeoutExpired) as exc:
            print(f"FAILED {context}\n{exc}", file=sys.stderr)
            print(f"Replay with scripts/fuzz.sh --seed {args.seed} --start {index} "
                  f"--count 1 --timeout {args.timeout} --verbose", file=sys.stderr)
            return 1
        if ms >= args.slow_ms:
            slow += 1
            print(f"SLOW {context} {ms:.1f}ms", file=sys.stderr)
        if args.verbose:
            print(context, op, form, policy, meter, *states, file=sys.stderr)
        counts["sources"][inputs[1].split("/")[0] if len(inputs) > 1 else inputs[0]] += 1
        counts["mutations"][op] += 1
        counts["formats"][form] += 1
        counts["options"][policy] += 1
        counts["resources"][meter] += 1
        for preset, state in zip(PRESETS, states):
            counts[preset][state] += 1
            if preset == "small" or states[0] != "limited":
                counts["comparisons"][preset] += 1
    if args.measure_cpu:
        after = resource.getrusage(resource.RUSAGE_CHILDREN)
        timing = dict(worker_user_s=after.ru_utime - before.ru_utime,
                      worker_system_s=after.ru_stime - before.ru_stime)
    print(json.dumps(dict(seed=args.seed, start=args.start, cases=args.count,
                          slow=slow, **timing, **counts), sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
