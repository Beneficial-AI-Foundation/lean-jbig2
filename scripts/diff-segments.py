#!/usr/bin/env python3
"""Compare the Lean segment dump with the independent Python walker (task 1.8b, M1).

For every corpus stream -- the `.jb2`/`.jbig2` files under
`corpus/files/{jbig2dec,artifex-tests,serenity,hayro-jbig2}` (file organisation) and the
embedded streams of the `pdf_jbig2` group (every extracted `*.jb2e` with its
`/JBIG2Globals`, plus the group's `embedded-stream` entries), both taken from
`corpus/manifest.json` -- run `scripts/walk-segments.py` and the Lean dump
(`lake exe segment-dump`, or `--lean-cmd`) with the same arguments and compare their
stdout line by line. See `docs/segment-dump.md`.

Usage (from the repository root, stdlib only):
    python3 -I scripts/diff-segments.py [--lean-cmd CMD] [--walker-only] [-v]
Exit 0 iff no stream differs and no stream errors on exactly one side
(with --walker-only: always 0 unless the corpus is missing).
"""

import argparse
import json
import os
import shlex
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FILES = os.path.join(ROOT, "corpus", "files")
WALKER = [sys.executable, "-I", os.path.join(ROOT, "scripts", "walk-segments.py")]
FILE_GROUPS = ["jbig2dec", "artifex-tests", "serenity", "hayro-jbig2"]
ERROR_LINE = '{"kind":"error"}'


def corpus_streams():
    """Yield (label, args) with args relative to the repository root."""
    out = []
    for g in FILE_GROUPS:
        base = os.path.join(FILES, g)
        for dirpath, dirnames, filenames in os.walk(base):
            dirnames.sort()
            for name in sorted(filenames):
                if name.endswith((".jb2", ".jbig2")):
                    p = os.path.relpath(os.path.join(dirpath, name), ROOT)
                    out.append((p, [p]))
    with open(os.path.join(ROOT, "corpus", "manifest.json")) as f:
        manifest = json.load(f)
    pdf = manifest["groups"]["pdf_jbig2"]
    rel = lambda p: os.path.join("corpus", "files", p)
    for entry in pdf.get("files", []):
        if "embedded-stream" in entry.get("roles", []):
            args = ["--embedded", rel(entry["path"])]
            if entry.get("globals"):
                args.append(rel(entry["globals"]))
            out.append((rel(entry["path"]), args))
        for im in (entry.get("jbig2_extract") or {}).get("images", []):
            args = ["--embedded", rel(im["stream"]["path"])]
            if im.get("globals"):           # null when the image has no /JBIG2Globals
                args.append(rel(im["globals"]["path"]))
            out.append((rel(im["stream"]["path"]), args))
    return out


def run(cmd, args):
    try:
        p = subprocess.run(cmd + args, cwd=ROOT, capture_output=True, timeout=600)
    except subprocess.TimeoutExpired:
        return None, ["<timeout>"]
    except OSError as e:
        return None, [f"<cannot run: {e}>"]
    lines = p.stdout.decode("utf-8", "replace").splitlines()
    return p.returncode, lines


def is_error(code, lines):
    return code == 1 and lines == [ERROR_LINE]


def walker_reason(args):
    p =subprocess.run(WALKER + ["--debug"] + args, cwd=ROOT, capture_output=True)
    return p.stderr.decode("utf-8", "replace").strip()


def roles_of(manifest_roles, path):
    r = manifest_roles.get(os.path.relpath(path, os.path.join("corpus", "files")))
    return f" [{','.join(r)}]" if r else ""


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--lean-cmd", default="lake exe segment-dump",
                    help="command printing the Lean dump (default: %(default)s)")
    ap.add_argument("--walker-only", action="store_true",
                    help="run only the walker and summarise its errors")
    ap.add_argument("-v", "--verbose", action="store_true")
    a = ap.parse_args()
    if not os.path.isdir(FILES):
        print("corpus/files missing: run python3 -I scripts/fetch-corpus.py", file=sys.stderr)
        return 2
    streams = corpus_streams()
    with open(os.path.join(ROOT, "corpus", "manifest.json")) as f:
        m = json.load(f)
    roles = {e["path"]: e.get("roles", []) for g in m["groups"].values()
             for e in g.get("files", []) if isinstance(e, dict) and "path" in e}

    if a.walker_only:
        ok = err = bad = 0
        nsegs = 0
        errors = []
        for label, args in streams:
            code, lines = run(WALKER, args)
            if code == 0:
                ok += 1
                nsegs += len(lines) - 2
            elif is_error(code, lines):
                err += 1
                errors.append((label, walker_reason(args)))
            else:
                bad += 1
                errors.append((label, f"unexpected exit {code}: {lines[:2]}"))
        print(f"walker: {len(streams)} streams, {ok} parsed ({nsegs} segments), "
              f"{err} errors, {bad} crashes")
        for label, why in errors:
            print(f"  ERROR {label}{roles_of(roles, label)}: {why}")
        return 1 if bad else 0

    lean = shlex.split(a.lean_cmd)
    same = differ = both_err = one_err = 0
    report = []
    for label, args in streams:
        wc, wl = run(WALKER, args)
        lc, ll = run(lean, args)
        if wc not in (0, 1) or (wc == 1 and not is_error(wc, wl)):
            report.append(f"WALKER CRASH {label}: exit {wc} {wl[:2]}")
        werr, lerr = is_error(wc, wl), is_error(lc, ll)
        if werr and lerr:
            both_err += 1
            if a.verbose:
                report.append(f"both error {label}")
        elif werr or lerr:
            one_err += 1
            side = "walker" if werr else "lean"
            other = ll if werr else wl
            report.append(f"ONE ERRORS ({side}) {label}{roles_of(roles, label)}"
                          f" -- other side exit {lc if werr else wc}, "
                          f"{len(other)} lines, first: {other[0] if other else '<none>'}")
        elif wl == ll and wc == lc == 0:
            same += 1
        else:
            differ += 1
            i = next((k for k in range(max(len(wl), len(ll)))
                      if k >= len(wl) or k >= len(ll) or wl[k] != ll[k]), None)
            if i is None:
                msg = f"exit codes walker {wc}, lean {lc}"
            else:
                w = wl[i] if i < len(wl) else "<missing>"
                l_ = ll[i] if i < len(ll) else "<missing>"
                msg = f"line {i + 1}\n    walker: {w}\n    lean:   {l_}"
            report.append(f"DIFFER {label}{roles_of(roles, label)}: {msg}")
    for r in report:
        print(r)
    print(f"{len(streams)} streams: {same} identical, {differ} differ, "
          f"{both_err} both error, {one_err} one errors")
    return 1 if differ or one_err else 0


if __name__ == "__main__":
    sys.exit(main())
