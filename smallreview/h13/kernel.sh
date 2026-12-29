#!/bin/sh
# Run in this directory. Put the directory containing SunReflect.olean,
# its dependencies and the matching mathlib on LEAN_PATH first.
set -eu
export LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=1
export LEAN_PATH="$PWD:$LEAN_PATH"
while read -r mod; do
  echo "Checking $mod"
  lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$mod.olean" "$mod.lean"
done < order.txt
