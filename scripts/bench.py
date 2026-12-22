"""Compare the compiled Lean decoder and jbig2dec on corpus/manifest.json (Plan §§6, 8.6).

Run lake build bench first. Both processes read the same inputs and write fresh
concatenated P4 pages. Wall time includes startup and file I/O. One warm-up per
decoder precedes alternating timed pairs. The Lean warm-up reports stage times
separately so instrumentation and JSON printing never enter the speed comparison.
Every invocation must produce the same pages as the reference warm-up.

With --in-process, time fresh decodes from memory through all output pages,
including parsing, validation and globals. Exclude startup, reads, PBM output,
and reporting for both decoders. Requires cc and libjbig2dec 0.20 at runtime.
The standalone C helper is built in a temporary directory.
"""

import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
from statistics import median
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
FILES = ROOT / "corpus/files"
BENCH = ROOT / ".lake/build/bin/bench"
STAGES = ("parse_ns", "validate_ns", "decode_ns", "output_ns")
HEADER = re.compile(rb"P4\s+(\d+)\s+(\d+)\s")
# The dictionary is reused after release in this stream (docs/deviations-from-spec.md).
DEAD_REFS = "artifex-tests/jbig2/t89-halftone/200-4-0-stripe.jb2"


def pages(data):
    """Read both writers' P4 format, consuming exactly one separator after height."""
    result = []
    pos = 0
    while pos < len(data):
        header = HEADER.match(data, pos)
        if not header:
            raise ValueError(f"bad PBM header at byte {pos}")
        w, h = map(int, header.groups())
        stride = (w + 7) // 8
        pos = header.end() + stride * h
        if not w or not h or pos > len(data):
            raise ValueError(f"empty or truncated {w}x{h} page")
        pixels = bytearray(data[header.end():pos])
        if w % 8:
            mask = (255 << (8 - w % 8)) & 255
            for i in range(stride - 1, len(pixels), stride):
                pixels[i] &= mask
        result.append(dict(width=w, height=h, sha256=hashlib.sha256(pixels).hexdigest()))
    if not result:
        raise ValueError("empty PBM")
    return result


def run(command, output, expected=None):
    """Time only the child process. Check the result after stopping the clock."""
    output.unlink(missing_ok=True)
    start = time.perf_counter_ns()
    # As in bench-jbig2dec.sh, use a blocking wait to avoid timeout polling delays.
    child = subprocess.run(command, capture_output=True)
    elapsed = time.perf_counter_ns() - start
    # jbig2dec can return zero even after a fatal error.
    diagnostic = child.stdout + child.stderr
    if child.returncode or b"FATAL ERROR" in diagnostic.upper():
        detail = diagnostic.decode("utf-8", "replace").strip()[-300:]
        raise ValueError(f"{command[0]} exited {child.returncode}: {detail}")
    try:
        actual = pages(output.read_bytes())
    except (OSError, ValueError) as exc:
        raise ValueError(f"{command[0]}: {exc}") from exc
    if expected is not None and actual != expected:
        raise ValueError(f"{command[0]} PBM mismatch: got {actual}, expected {expected}")
    return elapsed, actual, child.stdout


def request(worker, name, output, expected):
    """The worker reads one newline and reports nanoseconds after closing the PBM."""
    output.unlink(missing_ok=True)
    worker.stdin.write(b"\n")
    worker.stdin.flush()
    response = worker.stdout.readline()
    if not re.fullmatch(rb"[1-9]\d*\n", response):
        raise ValueError(f"{name} worker failed or returned invalid timing {response!r}")
    actual = pages(output.read_bytes())
    if actual != expected:
        raise ValueError(f"{name} PBM mismatch: got {actual}, expected {expected}")
    return int(response)


def in_process_samples(lean, oracle, output, expected, runs):
    """Keep both workers alive. Wait for verification before sending each request."""
    samples = {"jbig2dec": [], "lean": []}
    pipes = dict(stdin=subprocess.PIPE, stdout=subprocess.PIPE)
    with subprocess.Popen(oracle, **pipes) as c, subprocess.Popen(lean, **pipes) as lean_worker:
        pair = [("jbig2dec", c), ("lean", lean_worker)]
        for name, worker in pair:
            request(worker, name, output, expected)  # discarded warm-up in each worker
        for _ in range(runs):
            for name, worker in pair:
                samples[name].append(request(worker, name, output, expected))
            pair.reverse()
        for name, worker in pair:
            worker.stdin.close()
            if worker.stdout.read() or worker.wait():
                raise ValueError(f"{name} worker did not exit cleanly")
    return samples


def measure(entry, ref, output, runs, helper=None):
    source = FILES / entry["path"]
    globals_arg = [FILES / entry["globals"]] if entry.get("globals") else []
    for path in [source, *globals_arg]:
        if not path.is_file():
            raise ValueError(f"missing {path}")
    lean = [BENCH]
    oracle = [ref, "-q"]
    if entry.get("embedded"):
        lean.append("--embedded")
        oracle.append("-e")
    if entry["path"] == DEAD_REFS:
        lean.append("--dead-refs")
    lean.extend([source, output, *globals_arg])
    oracle.extend(["-t", "pbm", "-o", output, *globals_arg, source])

    _, expected, _ = run(oracle, output)
    _, _, stdout = run([BENCH, "--stages", *lean[1:]], output, expected)
    stages = json.loads(stdout)
    if not isinstance(stages, dict) or any(
        type(stages.get(k)) is not int or stages[k] < 0 for k in STAGES
    ):
        raise ValueError(f"invalid Lean stage times: {stages}")

    if helper:
        mode = "--embedded" if entry.get("embedded") else "--file"
        c = [helper, str(len(expected)), mode, source, output, *globals_arg]
        worker = [BENCH, "--in-process", str(runs + 1), *lean[1:]]
        samples = in_process_samples(worker, c, output, expected, runs)
    else:
        samples = {"jbig2dec": [], "lean": []}
        pair = [("jbig2dec", oracle), ("lean", lean)]
        for _ in range(runs):
            for name, cmd in pair:
                elapsed, _, _ = run(cmd, output, expected)
                samples[name].append(elapsed)
            pair.reverse()
    med = {name: median(times) for name, times in samples.items()}
    return dict(pages=expected, stages=stages, samples_ns=samples, median_ns=med,
                ratio=med["lean"] / med["jbig2dec"], within_2x=med["lean"] <= 2 * med["jbig2dec"])


def report(data):
    print(f'{data["date"]} · {data["platform"]} · {data["jbig2dec"]} · {data["toolchain"]}')
    scope = "process"
    if data["mode"] == "in-process":
        scope = "in-process decode"
        print(f'Reference library {data["library"]}. Both timers include fresh decoder setup, '
              'globals and page retrieval. File I/O, PBM formatting and reporting are excluded.')
    print(f'\nSingle-thread {scope} medians over {data["runs"]} runs. '
          'Stage times from the separate Lean warm-up. All times in ms.\n')
    print("| input | jbig2dec | Lean | ratio | ≤2× | parse | validate | decode | output |")
    print("|---|---:|---:|---:|---|---:|---:|---:|---:|")
    for row in data["results"]:
        name = Path(row["path"]).name
        if row["dead_refs"]:
            name += " (--dead-refs)"
        if "error" in row:
            print(f"| {name} | ERROR |")
            continue
        med = row["median_ns"]
        times = [med["jbig2dec"], med["lean"]]
        cells = [name, *(f"{ns/1e6:.3f}" for ns in times), f'{row["ratio"]:.2f}×',
                 "yes" if row["within_2x"] else "no",
                 *(f'{row["stages"][k]/1e6:.3f}' for k in STAGES)]
        print("| " + " | ".join(cells) + " |")
    print(f'\n{data["validated"]}/{len(data["results"])} validated, '
          f'{data["within_2x"]} within 2×.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--runs", type=int, default=5, help="timed pairs per input (default 5)")
    parser.add_argument("--json", nargs="?", const="-", metavar="FILE",
                        help="save raw nanosecond samples and page hashes (default stdout)")
    parser.add_argument("--check", action="store_true", help="require ≤2× on every input")
    parser.add_argument("--in-process", action="store_true",
                        help="time production decode from memory in each worker")
    args = parser.parse_args()
    if args.runs < 1:
        parser.error("--runs must be positive")
    ref = shutil.which("jbig2dec")
    if not ref:
        print("bench: jbig2dec not found, skipping", file=sys.stderr)
        return int(args.check)
    if not os.access(BENCH, os.X_OK):
        parser.error("run lake build bench first")

    entries = json.loads((ROOT / "corpus/manifest.json").read_text())["benchmark"]["files"]
    if not entries:
        parser.error("empty benchmark set")
    os.environ["LEAN_NUM_THREADS"] = "1"
    version = subprocess.run([ref, "--version"], capture_output=True, text=True)
    rows = []
    data = dict(date=datetime.datetime.now(datetime.timezone.utc).isoformat(),
                platform=platform.platform(), toolchain=(ROOT / "lean-toolchain").read_text().strip(),
                jbig2dec=(version.stdout + version.stderr).strip(), runs=args.runs, results=rows)
    data["mode"] = "in-process" if args.in_process else "process"
    with tempfile.TemporaryDirectory(prefix="bench-") as tmp:
        helper = None
        if args.in_process:
            from ctypes.util import find_library
            cc, lib = shutil.which("cc"), find_library("jbig2dec")
            if not cc or not lib:
                print("bench: cc or libjbig2dec missing, skipping", file=sys.stderr)
                return int(args.check)
            helper = Path(tmp) / "bench-lib"
            link = f"-l:{lib}" if sys.platform.startswith("linux") else "-ljbig2dec"
            cmd = [cc, "-O2", "-std=c11", ROOT / "scripts/bench-lib.c", link, "-o", helper]
            if subprocess.run(cmd).returncode:
                return 1
            data["library"] = lib
        for entry in entries:
            row = dict(path=entry["path"], embedded=entry.get("embedded", False),
                       globals=entry.get("globals"), dead_refs=entry["path"] == DEAD_REFS)
            try:
                row.update(measure(entry, ref, Path(tmp) / "out.pbm", args.runs, helper))
            except (OSError, ValueError) as exc:
                row["error"] = str(exc)
                print(f'{entry["path"]}: {exc}', file=sys.stderr)
            rows.append(row)

    data["validated"] = sum("error" not in row for row in rows)
    data["within_2x"] = sum(row.get("within_2x", False) for row in rows)
    if args.json == "-":
        print(json.dumps(data, indent=2))
    else:
        if args.json:
            Path(args.json).write_text(json.dumps(data, indent=2) + "\n")
        report(data)
    return int(data["validated"] != len(rows) or
               (args.check and data["within_2x"] != len(rows)))


if __name__ == "__main__":
    sys.exit(main())
