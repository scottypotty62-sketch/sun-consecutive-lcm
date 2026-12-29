#!/bin/bash
# Optional direct witness diagnostics. The universal arithmetic check is in run.sh.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
archive="$(cd "${1:-$here/..}" && pwd)"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cd "$work"
test -d "$archive/tail"
ln -s "$archive/tail" tail
g++ -O3 -std=c++17 "$here/block.cpp" -lgmpxx -lgmp -o "$work/block"
python3 -B "$here/examples.py" "$work/block" \
    50 51 53 54 62 63 64 65 79 99 127 159 160 255 256 511 1024 4096
