#!/bin/sh
# Build once with lake build bench. See scripts/bench.sh --help for options.
set -eu
exec python3 -I "$(dirname "$0")/bench.py" "$@"
