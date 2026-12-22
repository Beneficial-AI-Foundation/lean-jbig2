#!/bin/sh
# From the repository root, run lake build fuzz before using this script.
set -eu
exec python3 -I "$(dirname "$0")/fuzz.py" "$@"
