#!/usr/bin/env bash
# jbig2dec baseline benchmark (Plan.md sections 6 and 8.6; task 0.7): wall time of
# `jbig2dec` (median of N runs) over the benchmark set of corpus/manifest.json.
#
# Usage: scripts/bench-jbig2dec.sh [--runs N] [--csv]
#   --runs N   timed runs per file (default 5; plus 1 warm-up)
#   --csv      print CSV instead of the Markdown table
#
# What is measured: whole-process wall time of `jbig2dec -q -t pbm -o OUT FILE` (process
# start, parse, decode, PBM write to a temporary directory), with time.perf_counter_ns. The
# first row, "(process start)", is `jbig2dec --version`: the fixed cost of starting the
# process, which dominates the small streams. Mpx = sum of width x height over the decoded
# pages. jbig2dec is single-threaded. Files missing from corpus/files (run
# scripts/fetch-corpus.py) are listed as such. Exits 0 with a message if jbig2dec is missing.
set -euo pipefail

runs=5; csv=0
while [ $# -gt 0 ]; do
  case "$1" in
    --runs) runs="${2:?--runs needs a value}"; shift 2 ;;
    --csv) csv=1; shift ;;
    -h|--help) sed -n '2,15p' "$0"; exit 0 ;;
    *) echo "unknown argument: $1" >&2; exit 2 ;;
  esac
done
case "$runs" in ''|*[!0-9]*|0) echo "--runs must be a positive integer" >&2; exit 2 ;; esac

if ! command -v jbig2dec >/dev/null 2>&1; then
  echo "bench-jbig2dec: jbig2dec not found; skipping (install it, e.g. apt-get install jbig2dec)"
  exit 0
fi

root="$(cd "$(dirname "$0")/.." && pwd)"
work="$(mktemp -d "${TMPDIR:-/tmp}/bench-jbig2dec.XXXXXX")"
trap 'rm -rf "$work"' EXIT

export BENCH_ROOT="$root" BENCH_WORK="$work" BENCH_RUNS="$runs" BENCH_CSV="$csv"
python3 -I -c '
import datetime, json, os, platform, re, statistics, subprocess, time

root, work = os.environ["BENCH_ROOT"], os.environ["BENCH_WORK"]
runs, csv = int(os.environ["BENCH_RUNS"]), os.environ["BENCH_CSV"] == "1"

def out(cmd):
    try:
        r = subprocess.run(cmd, capture_output=True, text=True)
        return r.stdout + r.stderr
    except OSError:
        return ""

def cpu_model():
    try:
        for l in open("/proc/cpuinfo"):
            if l.startswith("model name"):
                return l.split(":", 1)[1].strip()
    except OSError:
        pass
    lc = {l.split(":", 1)[0].strip(): l.split(":", 1)[1].strip() for l in out(["lscpu"]).splitlines() if ":" in l}
    vendor, model = lc.get("Vendor ID"), lc.get("Model name")
    if vendor and model == "-":
        return vendor + " (model name not exposed)"
    name = " ".join(x for x in (vendor, model) if x)
    return name or out(["sysctl", "-n", "machdep.cpu.brand_string"]).strip() or "unknown"

def os_name():
    try:
        for l in open("/etc/os-release"):
            if l.startswith("PRETTY_NAME="):
                return l.split("=", 1)[1].strip().strip("\"")
    except OSError:
        pass
    return platform.system()

info = [("date", datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d %H:%M UTC")),
        ("machine", platform.machine()), ("os", os_name()),
        ("kernel", platform.system() + " " + platform.release()),
        ("cpu", cpu_model()), ("cores (os.cpu_count)", str(os.cpu_count())),
        ("jbig2dec", out(["jbig2dec", "--version"]).strip() or "unknown"),
        ("runs per file", "%d (+1 warm-up), median" % runs)]

m = json.load(open(os.path.join(root, "corpus", "manifest.json")))
files = m["benchmark"]["files"]
o = os.path.join(work, "out.pbm")

def timed(cmd):
    t = time.perf_counter_ns()
    r = subprocess.run(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
    return r.returncode, (time.perf_counter_ns() - t) / 1e6, r.stderr

def pages_of(path):
    d = open(path, "rb").read()
    tok = re.compile(rb"P4\s+(\d+)\s+(\d+)\s")
    i, ps = 0, []
    while True:
        mm = tok.match(d, i)
        if not mm:
            return ps
        w, h = int(mm.group(1)), int(mm.group(2))
        ps.append((w, h)); i = mm.end() + ((w + 7) // 8) * h

def bench(cmd):
    timed(cmd)  # warm-up
    ts = []
    for _ in range(runs):
        rc, dt, _ = timed(cmd)
        if rc != 0:
            return None, None
        ts.append(dt)
    return statistics.median(ts), min(ts)

rows = []
med, mn = bench(["jbig2dec", "--version"])
rows.append(dict(file="(process start)", size="-", pages="-", dims="-", mpx=None, med=med, min=mn, err=""))
for ent in files:
    rel = ent["path"]
    p = os.path.join(root, "corpus", "files", rel)
    row = dict(file=os.path.basename(rel), size="-", pages="-", dims="-", mpx=None, med=None, min=None, err="")
    if not os.path.exists(p):
        row["err"] = "file missing (run scripts/fetch-corpus.py%s)" % (
            " and scripts/extract-pdf-jbig2.py --manifest" if ent.get("embedded") else "")
        rows.append(row); continue
    row["size"] = str(os.path.getsize(p))
    if ent.get("embedded"):
        # PDF-embedded stream (task 0.8): jbig2dec -e [globals] stream
        g = ent.get("globals")
        gp = [os.path.join(root, "corpus", "files", g)] if g else []
        cmd = ["jbig2dec", "-q", "-e", "-t", "pbm", "-o", o] + gp + [p]
    else:
        cmd = ["jbig2dec", "-q", "-t", "pbm", "-o", o, p]
    rc, _, err = timed(cmd)
    if rc != 0 or not os.path.exists(o):
        row["err"] = "decode failed: " + err.decode("utf-8", "replace").strip().splitlines()[-1:][0][:80] if err.strip() else "decode failed"
        rows.append(row); continue
    ps = pages_of(o)
    row["pages"] = str(len(ps))
    row["dims"] = " ".join(sorted({"%dx%d" % wh for wh in ps}))
    row["mpx"] = sum(w * h for w, h in ps) / 1e6
    row["med"], row["min"] = bench(cmd)
    if row["med"] is None:
        row["err"] = "a timed run failed"
    rows.append(row)

def f1(x): return "-" if x is None else "%.1f" % x
def mps(r): return "-" if not r["med"] or r["mpx"] is None else "%.0f" % (r["mpx"] / (r["med"] / 1000))
hdr = ["file", "bytes", "pages", "page size", "Mpx", "median ms", "min ms", "Mpx/s", "note"]
tab = [[r["file"], r["size"], r["pages"], r["dims"], "-" if r["mpx"] is None else "%.2f" % r["mpx"],
        f1(r["med"]), f1(r["min"]), mps(r), r["err"]] for r in rows]
if csv:
    print("# " + "; ".join(k + "=" + v for k, v in info))
    print(",".join(hdr))
    for t in tab:
        print(",".join(str(c).replace(",", ";") for c in t))
else:
    print("Machine:")
    for k, v in info:
        print("- %s: %s" % (k, v))
    print()
    print("| " + " | ".join(hdr) + " |")
    print("|" + "|".join(["---"] * len(hdr)) + "|")
    for t in tab:
        print("| " + " | ".join(str(c) for c in t) + " |")
'
