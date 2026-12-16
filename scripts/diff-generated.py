#!/usr/bin/env python3
"""Compare generated JBIG2 files decoded by `page-dump` and jbig2dec (task 4.8, Plan.md section 8).

The files come from the generated-streams suite (`Tests/Generated.lean`): with the
environment variable JBIG2_GENERATED_DIR set, the suite writes every file it generates to
that directory as `gen-NNNN.jb2`, plus `manifest.tsv` with one line per file:

    <name> TAB <sha1 of our pages, as `jbig2dec --hash` prints it, or "error"> TAB <reason>

where <reason> is "-" when jbig2dec 0.20 is expected to decode the file like us, or the
known jbig2dec gap the file hits (type 36 not implemented, a page refinement of a sub-area,
the extended template, GRTEMPLATE 1 with TPGRON, code table lines ending on a byte boundary;
see the module doc of `Tests/Generated.lean`).

For every file of the manifest this script runs

  * the Lean decoder: `lake exe page-dump --hash FILE` (or `--lean-cmd`), whose hash must
    equal the manifest's (the suite already checked those pages against the composed
    reference pages, spec decoders included);
  * the oracle: jbig2dec through `scripts/decode-ref.py`, exactly as `scripts/diff-pages.py`
    does (`ref_hash`: jbig2dec's own document hash, padding bits = default pixel).

Outcomes per file: "same" (reason "-", hashes equal); "known" (a known gap: jbig2dec differs
or fails as expected; with -v also when it happens to agree); otherwise "unexplained"
(a lean/manifest mismatch, a Lean crash, or a difference without a known reason).

Usage (from the repository root, stdlib only):

    # 1. generate (any runner of the suite works; `lake exe tests` runs every suite)
    JBIG2_GENERATED_DIR=/tmp/gen JBIG2_GENERATED_CASES=200 lake exe tests
    # 2. compare (needs `lake build page-dump`)
    python3 -I scripts/diff-generated.py /tmp/gen [--lean-cmd CMD] [-j JOBS] [-v]

    # or both at once: runs GEN_CMD with the two variables set, then compares
    python3 -I scripts/diff-generated.py /tmp/gen --generate 200 [--gen-cmd "lake exe tests"]
                                         [--seed N]

Exit 0 iff no unexplained outcome (jbig2dec missing: only the Lean hashes are checked
against the manifest, with a message); 1 otherwise; 2 on a usage error or a missing
manifest.
"""

import argparse
import concurrent.futures
import importlib.util
import os
import shlex
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def load_diff_pages():
    """scripts/diff-pages.py as a module (for `run`, `lean_hash` and `ref_hash`)."""
    path = os.path.join(ROOT, "scripts", "diff-pages.py")
    spec = importlib.util.spec_from_file_location("diff_pages", path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


DP = load_diff_pages()


def read_manifest(d):
    path = os.path.join(d, "manifest.tsv")
    out = []
    with open(path, encoding="utf-8") as fh:
        for n, line in enumerate(fh, 1):
            line = line.rstrip("\n")
            if not line:
                continue
            parts = line.split("\t")
            if len(parts) != 3:
                raise ValueError(f"{path}:{n}: expected 3 tab-separated fields")
            out.append((parts[0], parts[1], parts[2]))
    return out


def compare(lean, d, entry, tool):
    name, expected, reason = entry
    path = os.path.join(d, name)
    ls, lv = DP.lean_hash(lean, path)
    if ls == "crash":
        return "unexplained", f"LEAN CRASH {name}: {lv}"
    got = lv if ls == "ok" else "error"
    if got != expected:
        return "unexplained", (f"MANIFEST {name}: page-dump gives {got} ({lv}), the suite "
                               f"recorded {expected}")
    if not tool:
        return "lean_only", None
    rs, rv = DP.ref_hash(path)
    if rs == "skipped":
        return "lean_only", f"jbig2dec skipped by decode-ref.py: {name}"
    agree = (ls == "ok" and rs == "ok" and lv == rv) or (ls == "error" and rs == "error")
    if reason == "-":
        if agree:
            return "same", None
        why = (f"hashes differ: lean {lv}, jbig2dec {rv}" if ls == "ok" and rs == "ok"
               else f"lean {ls} {lv[-120:]}, jbig2dec {rs} {rv[-120:]}")
        return "unexplained", f"DIFFER {name}: {why}"
    if agree:
        return "known_agree", f"known gap but jbig2dec agrees {name}: {reason}"
    return "known", f"known deviation {name}: {reason}"


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("dir", help="directory with manifest.tsv and the generated files")
    ap.add_argument("--lean-cmd", default="lake exe page-dump",
                    help="command printing the Lean hash with --hash FILE (default: %(default)s)")
    ap.add_argument("--generate", type=int, metavar="N", default=None,
                    help="first run GEN_CMD with JBIG2_GENERATED_DIR=DIR, "
                         "JBIG2_GENERATED_CASES=N")
    ap.add_argument("--gen-cmd", default="lake exe tests",
                    help="command running the generated-streams suite (default: %(default)s)")
    ap.add_argument("--seed", type=int, default=None, help="JBIG2_GENERATED_SEED for --generate")
    ap.add_argument("-j", "--jobs", type=int, default=os.cpu_count() or 1)
    ap.add_argument("-v", "--verbose", action="store_true")
    a = ap.parse_args()
    d = os.path.abspath(a.dir)

    if a.generate is not None:
        os.makedirs(d, exist_ok=True)
        env = dict(os.environ, JBIG2_GENERATED_DIR=d, JBIG2_GENERATED_CASES=str(a.generate))
        if a.seed is not None:
            env["JBIG2_GENERATED_SEED"] = str(a.seed)
        try:
            p = subprocess.run(shlex.split(a.gen_cmd), cwd=ROOT, env=env)
        except OSError as e:
            print(f"cannot run {a.gen_cmd}: {e}")
            return 2
        if p.returncode != 0:
            print(f"warning: {a.gen_cmd} exited {p.returncode} (suite failures are reported "
                  "above); comparing what it wrote")

    try:
        entries = read_manifest(d)
    except (OSError, ValueError) as e:
        print(f"no usable manifest in {d}: {e}")
        return 2
    code, _, _ = DP.run(["jbig2dec", "--version"])
    tool = code == 0
    if not tool:
        print("jbig2dec not installed: only the Lean hashes are checked against the manifest")
    lean = shlex.split(a.lean_cmd)

    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, a.jobs)) as ex:
        results = list(ex.map(lambda e: compare(lean, d, e, tool), entries))
    counts = {}
    reasons = {}
    for e, (kind, msg) in zip(entries, results):
        counts[kind] = counts.get(kind, 0) + 1
        if kind in ("known", "known_agree"):
            for r in e[2].split("; "):
                k, ka = reasons.get(r, (0, 0))
                reasons[r] = (k + (kind == "known"), ka + (kind == "known_agree"))
        if msg and (kind == "unexplained" or a.verbose):
            print(msg)
    print(f"{len(entries)} generated files: {counts.get('same', 0)} identical with jbig2dec, "
          f"{counts.get('known', 0)} known deviations, {counts.get('known_agree', 0)} known "
          f"gaps where jbig2dec agrees anyway, {counts.get('lean_only', 0)} checked against "
          f"the manifest only, {counts.get('unexplained', 0)} unexplained")
    for r, (k, ka) in sorted(reasons.items()):
        print(f"  {r}: in {k} known deviations, {ka} agreeing files")
    return 1 if counts.get("unexplained") else 0


if __name__ == "__main__":
    sys.exit(main())
