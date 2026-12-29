#!/bin/bash
# Full independent numerical replay. Run from any directory with bash.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
archive="$(cd "${1:-$here/..}" && pwd)"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cd "$work"
for part in integer intermediate tail; do
    test -d "$archive/$part"
    ln -s "$archive/$part" "$part"
done
mkdir logs
export PYTHONDONTWRITEBYTECODE=1
python3 "$here/infinite.py"
for check in correction octave tail_schedule; do
    g++ -O3 -std=c++17 "$here/$check.cpp" -lgmpxx -lgmp -o "$work/$check"
done
"$work/correction"
python3 "$here/prepare.py" | "$work/octave" >logs/octaves.dat
python3 "$here/verify_paths.py"
python3 "$here/net_rows.py" | "$work/tail_schedule"
echo "PASS referee arithmetic cross-checks"
