#!/usr/bin/env bash
# Run in a disposable copy. LEAN_PATH must already include Mathlib and
# the project modules compiled with the same version of Lean.
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS --quiet
cd lean
export LEAN_PATH="$PWD:${LEAN_PATH:?Set LEAN_PATH first}"
while read -r module
do
    printf 'Checking %s\n' "$module"
    lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$module.olean" "$module.lean"
done <../lean-order.txt
