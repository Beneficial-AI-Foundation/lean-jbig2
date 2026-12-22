#!/usr/bin/env bash
# Replay the three libraries through lean4lean (Plan §7, task 11.4).
# Adapted from LeanPDF SRC/TOOLS/lean4lean-check.sh at de8a87b86ef1d71bd982041716fecfa41ad7435b.
# Copyright (c) 2026 Beneficial AI Foundation. MIT license, see ../LICENSE.
#
# After lake build, run
#   scripts/lean4lean-check.sh --strict [--work DIR] [MODULE ...]
#
# Each MODULE selects a library module and its descendants. Without arguments
# the script checks JBIG2, JBIG2Spec and JBIG2Encode, including their umbrellas.
# Missing .olean files and unmatched selectors always fail. Each exact module
# runs on its own main thread to avoid the smaller stacks of task workers.
# The Replay API checks the module's safe, total declarations against its
# imports. This is a second kernel implementation, derived from the original
# kernel. It can share bugs and does not verify generated native code.
#
# The checker and its Batteries dependency are separate from the project's
# Lake package. Only pinned, SHA-256 verified source archives are unpacked.
# Build with lake -d and run from the project root.
#
# --work DIR    retain a fresh child directory in DIR for inspection
# --fetch-only  verify and unpack the checker sources without building
# --strict      fail on a missing tool or mismatched toolchain (required in CI)
# --help        show this text
set -euo pipefail

L4L_REV=23fd0341e823a332ce5df21a1897c8afcbf34471
L4L_SHA256=eddc426e433c9acebc7dd811d7869a10bd07a212d3e87beab349ecd451a9d57e
L4L_TOOLCHAIN=leanprover/lean4:v4.36.0
BAT_REV=b4b25a3886a16daacaf6615c2eea7170a6e8f458
BAT_SHA256=dfb91e30d8a0f7665d3b7c1ca7ffcae70e973d35a6a6cea09a913589a64fd016

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
repo="$(cd "$here/.." && pwd)"
cd "$repo"

work="" fetch_only=0 strict=0
modules=()
while [ $# -gt 0 ]; do
  case "$1" in
    --work)
      if [ -z "${2:-}" ]; then echo "--work needs a directory" >&2; exit 2; fi
      work="$2"; shift ;;
    --fetch-only) fetch_only=1 ;;
    --strict) strict=1 ;;
    -h|--help) sed -n '2,/^set -/ { /^#/p; }' "$here/lean4lean-check.sh"; exit 0 ;;
    -*) echo "usage: $0 [--work DIR] [--fetch-only] [--strict] [MODULE ...]" >&2; exit 2 ;;
    *) modules+=("$1") ;;
  esac
  shift
done
[ ${#modules[@]} -gt 0 ] || modules=(JBIG2 JBIG2Spec JBIG2Encode)

skip() {  # skip MESSAGE: a condition under which the check cannot run on this machine
  if [ "$strict" = 1 ]; then
    echo "lean4lean-check: ERROR: $1" >&2
    exit 1
  fi
  echo "lean4lean-check: SKIPPED: $1" >&2
  exit 0
}

ours="$(tr -d '[:space:]' < lean-toolchain)"
if [ "$ours" != "$L4L_TOOLCHAIN" ]; then
  skip "project toolchain $ours differs from $L4L_TOOLCHAIN at lean4lean ${L4L_REV:0:12}. Update both pins and hashes together."
fi
for t in curl tar lake; do
  command -v "$t" >/dev/null || skip "$t not found"
done
if command -v sha256sum >/dev/null; then
  sha256() { sha256sum "$1" | cut -d' ' -f1; }
elif command -v shasum >/dev/null; then
  sha256() { shasum -a 256 "$1" | cut -d' ' -f1; }
else
  skip "neither sha256sum nor shasum found"
fi

if [ -z "$work" ]; then
  work="$(mktemp -d)"
  trap 'rm -rf "$work"' EXIT
else
  mkdir -p "$work"
  work="$(mktemp -d "$(cd "$work" && pwd)/check.XXXXXXXX")"
fi
dl="$work/download"
src="$work/src"
mkdir "$dl" "$src"

# Enumerate from source. Listing built artifacts alone could silently miss a
# module whose build was incomplete, or replay a stale, deleted module.
mods=()
if [ "$fetch_only" = 0 ]; then
  for root in JBIG2 JBIG2Spec JBIG2Encode; do
    if [ ! -f "$root.lean" ] || [ ! -d "$root" ]; then
      echo "lean4lean-check: missing library $root" >&2
      exit 1
    fi
  done
  for m in "${modules[@]}"; do
    if ! [[ $m =~ ^JBIG2(Spec|Encode)?(\.[a-zA-Z0-9_]+)*$ ]]; then
      echo "lean4lean-check: invalid module $m" >&2
      exit 2
    fi
    rel="${m//.//}"
    : > "$work/selection"
    if [ -f "$rel.lean" ]; then printf '%s\n' "$rel.lean" >> "$work/selection"; fi
    if [ -d "$rel" ]; then find "$rel" -name '*.lean' >> "$work/selection"; fi
    if [ ! -s "$work/selection" ]; then
      echo "lean4lean-check: no source modules for $m" >&2
      exit 1
    fi
    cat "$work/selection" >> "$work/sources"
  done
  LC_ALL=C sort -u "$work/sources" > "$work/sorted"
  while IFS= read -r f; do
    rel="${f%.lean}"
    obj=".lake/build/lib/lean/$rel.olean"
    # Replay prefers the private part when it exists. Fail closed if
    # a split module would otherwise replay only its public interface.
    parts=("$obj")
    if [ -e "$obj.server" ] || [ -e "$obj.private" ] || grep -Eq '^module[[:space:]]*$' "$f"; then
      parts+=("$obj.server" "$obj.private")
    fi
    for part in "${parts[@]}"; do
      if [ ! -s "$part" ]; then
        echo "lean4lean-check: missing or empty $part (run lake build first)" >&2
        exit 1
      fi
    done
    mods+=("${rel//\//.}")
  done < "$work/sorted"
  [ "${#mods[@]}" -gt 0 ] || { echo "lean4lean-check: no modules to replay" >&2; exit 1; }
fi

fetch() {  # fetch OWNER/REPO REV SHA256 NAME
  local url="https://codeload.github.com/$1/tar.gz/$2" out="$dl/$4.tar.gz" got
  echo "lean4lean-check: fetching $1 @ ${2:0:12}"
  curl -sSfL --proto =https --retry 3 --max-time 300 --max-filesize 104857600 -o "$out" "$url"
  got="$(sha256 "$out")"
  if [ "$got" != "$3" ]; then
    echo "lean4lean-check: SHA-256 mismatch for $1 @ $2: expected $3, got $got" >&2
    exit 1
  fi
  mkdir -p "$src/$4"
  # GitHub archives hold one top-level directory <repo>-<rev>/; strip it. No absolute or
  # parent paths are accepted (tar refuses them by default; checked again below).
  tar -tzf "$out" > "$dl/members"
  if grep -Eq '(^/|(^|/)\.\.(/|$))' "$dl/members"; then
    echo "lean4lean-check: $1 archive holds absolute or .. paths; refusing" >&2
    exit 1
  fi
  tar -xzf "$out" -C "$src/$4" --strip-components=1
}

fetch digama0/lean4lean "$L4L_REV" "$L4L_SHA256" lean4lean
fetch leanprover-community/batteries "$BAT_REV" "$BAT_SHA256" batteries

for name in lean4lean batteries; do
  got_tc="$(tr -d '[:space:]' < "$src/$name/lean-toolchain")"
  if [ "$got_tc" != "$L4L_TOOLCHAIN" ]; then
    echo "lean4lean-check: $name declares $got_tc, expected $L4L_TOOLCHAIN" >&2
    exit 1
  fi
done

if [ "$fetch_only" = 1 ]; then
  echo "lean4lean-check: verified and unpacked into $src (--fetch-only: nothing built)"
  exit 0
fi

# Only build the checker with a path dependency on the verified Batteries.
for name in lean4lean batteries; do
  for file in lakefile.lean lake-manifest.json; do
    if [ -e "$src/$name/$file" ]; then mv "$src/$name/$file" "$src/$name/$file.orig"; fi
  done
done
cat >"$src/batteries/lakefile.toml" <<EOF
name = "batteries"

[[lean_lib]]
name = "Batteries"
EOF
cat >"$src/lean4lean/lakefile.toml" <<EOF
name = "lean4lean"

[[require]]
name = "batteries"
path = "../batteries"

[[lean_lib]]
name = "Lean4Lean"

[[lean_exe]]
name = "l4lexact"
root = "ExactMain"
supportInterpreter = true
EOF
# Our own driver (upstream Main.lean selects modules by name *prefix* and replays the matches
# on parallel task threads with Lean's fixed default thread stack). This one replays exactly
# the module names given, one after another on the main thread, whose stack `ulimit -s`
# controls. It calls the same Lean4Lean.Replay.replayFromImports; the check is unchanged.
cat >"$src/lean4lean/ExactMain.lean" <<'EOF'
import Lean4Lean.Replay

open Lean hiding Environment Exception
open Lean4Lean.Replay

/-- `--config:field=value` flags overlaid on the default `FuelConfig` through its JSON form. -/
def fuelOfFlags (flags : List String) : IO Lean4Lean.FuelConfig := do
  let mut obj := match Lean.toJson (({} : Lean4Lean.FuelConfig)) with
    | .obj m => m
    | _ => Std.TreeMap.Raw.empty
  for flag in flags do
    let some rest := flag.dropPrefix? "--config:"
      | throw <| IO.userError s!"unknown flag {flag}"
    let [field, value] := rest.toString.splitOn "="
      | throw <| IO.userError s!"malformed flag {flag}"
    unless obj.contains field do throw <| IO.userError s!"unknown fuel field {field}"
    match Lean.Json.parse value with
    | .ok j => obj := obj.insert field j
    | .error _ => throw <| IO.userError s!"bad value in {flag}"
  IO.ofExcept (Lean.fromJson? (.obj obj))

/-- Replay exactly the given modules (no prefix matching), sequentially, on this thread. -/
unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let (flags, mods) := args.partition fun s => s.startsWith "-"
  let fuel ← fuelOfFlags flags
  let mut n := 0
  let mut err := false
  for arg in mods do
    let m := arg.toName
    if m.isAnonymous then throw <| IO.userError s!"Could not resolve module: {arg}"
    try
      n := n + (← replayFromImports m (fuel := fuel))
    catch e =>
      IO.eprintln s!"lean4lean found a problem in {m}:\n{e.toString}"
      err := true
  if err then return 1
  println! "checked {n} declarations"
  return 0
EOF
echo "lean4lean-check: building the checker (lake -d $src/lean4lean build l4lexact)"
lake -d "$src/lean4lean" build l4lexact
checker="$src/lean4lean/.lake/build/bin/l4lexact"
[ -x "$checker" ] || { echo "lean4lean-check: $checker not built" >&2; exit 1; }

# Stack. lean4lean's recursion is bounded by fuel (below), not by the native stack, and the
# raised recDepth lets it recurse far deeper than 8 MiB of stack holds. The driver runs on
# the main thread, whose stack is the process limit, so raise it (hard limit permitting).
ulimit -s unlimited 2>/dev/null || ulimit -s "$(ulimit -H -s)" 2>/dev/null || true
echo "lean4lean-check: stack limit: $(ulimit -s)"

# L4L_MODULE_TIMEOUT limits each run in seconds when timeout or gtimeout
# exists. After L4L_TOTAL_TIMEOUT seconds of replay, refuse to start any
# further modules and fail the check.
tmo=""
for c in timeout gtimeout; do
  if command -v "$c" >/dev/null; then tmo="$c"; break; fi
done
mod_limit="${L4L_MODULE_TIMEOUT:-1200}" total_limit="${L4L_TOTAL_TIMEOUT:-2700}"
t0=$(date +%s)

# Fuel: lean4lean bounds its recursion and unfolding by FuelConfig (Lean4Lean/FuelConfig.lean)
# instead of the native stack. The defaults here match LeanPDF's checker.
# Raising fuel only lets the checker run longer. All checks still apply.
read -r -a fuel <<<"${L4L_FUEL:---config:recDepth=1000000 --config:whnf=10000000 --config:whnfEager=100000000 --config:lazyDelta=1000000}"

echo "lean4lean-check: re-checking ${#mods[@]} module(s), exact names, fuel: ${fuel[*]}"
# A rejection, crash or timeout all fail the check. Only signal exits
# are retried (L4L_RETRIES controls the maximum number of attempts).
status=0 checked=0 failed=() crashed=() timedout=() skipped=()
retries="${L4L_RETRIES:-3}"
for m in "${mods[@]}"; do
  if [ $(( $(date +%s) - t0 )) -ge "$total_limit" ]; then
    skipped+=("$m")
    continue
  fi
  try=1
  while :; do
    start=$(date +%s)
    set +e
    out="$(lake env ${tmo:+$tmo "$mod_limit"} "$checker" "${fuel[@]}" "$m" 2>&1)"
    rc=$?
    set -e
    secs=$(( $(date +%s) - start ))
    if [ "$rc" -ge 128 ] && [ "$try" -lt "$retries" ]; then
      echo "crash  $m (exit $rc, signal $((rc - 128)); try $try of $retries, retrying)"
      try=$((try + 1))
      continue
    fi
    break
  done
  if [ "$rc" = 0 ]; then
    if [[ $out =~ checked\ ([0-9]+)\ declarations$ ]]; then
      checked=$((checked + BASH_REMATCH[1]))
      echo "ok     $m (${secs} s) ${BASH_REMATCH[0]}"
      continue
    fi
    echo "lean4lean-check: missing replay count for $m" >&2
    rc=1
  fi
  printf '%s\n' "$out" | tail -n 20 >&2
  if [ "$rc" = 124 ] && [ -n "$tmo" ]; then
    echo "TIMEOUT $m (over ${mod_limit} s; tool problem, not a kernel rejection)"
    timedout+=("$m")
  elif [ "$rc" -ge 128 ]; then
    echo "CRASH  $m (exit $rc, signal $((rc - 128)); ${secs} s, after $try tries; tool crash, not a kernel rejection)"
    crashed+=("$m")
  else
    echo "FAIL   $m (exit $rc; ${secs} s; kernel rejection or driver error)"
    failed+=("$m")
  fi
  status=1
done
if [ ${#skipped[@]} -gt 0 ]; then
  echo "TIMEOUT overall limit ${total_limit} s reached; not checked: ${skipped[*]}"
  status=1
fi
echo "lean4lean-check: $checked declarations, ${#mods[@]} module(s): ${#failed[@]} rejected/failed${failed[*]:+: ${failed[*]}}; ${#crashed[@]} crashed${crashed[*]:+: ${crashed[*]}}; ${#timedout[@]} timed out${timedout[*]:+: ${timedout[*]}}; ${#skipped[@]} not run"
exit $status
