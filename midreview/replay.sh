#!/usr/bin/env bash
# Run a full audit in a disposable directory using the numerical inputs.
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c param.sha256
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cp bounds.py constants.py enumerate.py make_input.py profile.cpp quad_by_sum.py scale.py "$work"
cp -R inputs "$work"
cd "$work"
python3 -B -c 'if not __debug__: raise RuntimeError("Enable Python assertions")'
python3 -B quad_by_sum.py
python3 -B scale.py
python3 -B make_input.py >profile.in
g++ -O3 -std=c++17 -Wall -Wextra profile.cpp -lgmpxx -lgmp -o profile
./profile <profile.in >profile.out
python3 -B bounds.py
