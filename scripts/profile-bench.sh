#!/usr/bin/env bash
# Plan.md §§6, 8.6. Profile the same whole process as scripts/bench.sh.
set -eu
cd "$(dirname "$0")/.."
exec python3 -I - "$@" <<'PY'
import argparse
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import tempfile

parser = argparse.ArgumentParser(
    prog="scripts/profile-bench.sh",
    description="Profile one compiled decode with Callgrind. Run 'lake build bench' first.",
    epilog="Example: scripts/profile-bench.sh 042_1.jb2. "
           "Costs are instructions including startup and PBM output. "
           "Use scripts/bench.sh for wall times.")
parser.add_argument("--list", action="store_true", help="list benchmark paths")
parser.add_argument("entry", nargs="?", help="manifest path or unique basename")
args = parser.parse_args()

corpus = Path("corpus/files")
entries = json.loads(Path("corpus/manifest.json").read_text())["benchmark"]["files"]
if args.list:
    for entry in entries:
        print(entry["path"], entry["why"], sep="\t")
    raise SystemExit(0)

matches = [e for e in entries if args.entry in (e["path"], Path(e["path"]).name)]
if len(matches) != 1:
    parser.error("select exactly one benchmark by path or unique basename (see --list)")
entry, bench = matches[0], Path(".lake/build/bin/bench")
if not shutil.which("valgrind"):
    print("profile-bench: valgrind missing, skipping")
    raise SystemExit(0)
if not os.access(bench, os.X_OK):
    parser.error("compiled benchmark missing, run 'lake build bench'")

stream = corpus / entry["path"]
globals_files = [corpus / entry["globals"]] if entry.get("globals") else []
for path in [stream, *globals_files]:
    if not path.is_file():
        parser.error(f"missing {path}, run 'python3 -I scripts/fetch-corpus.py'"
                     + (" then 'python3 -I scripts/extract-pdf-jbig2.py --manifest'"
                        if entry.get("embedded") else ""))

flags = ["--embedded"] if entry.get("embedded") else []
# Only this benchmark needs retention tolerance (Tests/Structure.lean knownDeviations).
if entry["path"] == "artifex-tests/jbig2/t89-halftone/200-4-0-stripe.jb2":
    flags.append("--dead-refs")

with tempfile.TemporaryDirectory() as tmp:
    profile = Path(tempfile.mkdtemp(prefix=stream.name + "-", dir=".lake")) / "callgrind.out"
    cmd = ["valgrind", "--tool=callgrind", f"--callgrind-out-file={profile}",
           str(bench), *flags, str(stream), f"{tmp}/out.pbm", *map(str, globals_files)]
    print("LEAN_NUM_THREADS=1", shlex.join(cmd), flush=True)
    result = subprocess.run(cmd, env=dict(os.environ, LEAN_NUM_THREADS="1"))
    if result.returncode:
        raise SystemExit(result.returncode)

print(f"Callgrind profile saved to {profile}", flush=True)
if shutil.which("callgrind_annotate"):
    os.execlp("callgrind_annotate", "callgrind_annotate", "--auto=no", "--threshold=95", str(profile))
PY
