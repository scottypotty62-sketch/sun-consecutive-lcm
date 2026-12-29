#!/bin/bash
# Build with an installed matching Lean and prebuilt TailScalar and
# DivisorNets in the indicated directories. External Mathlib dependencies
# must also be present on LEAN_PATH.
set -euo pipefail
cd "$(dirname "$0")"
sha256sum --check --quiet CHECKSUMS.sha256
export LEAN_PATH="$PWD:$PWD/../../largereview:$PWD/../../lean:${LEAN_PATH:-}"
export LEAN_NUM_THREADS=1
export MALLOC_ARENA_MAX=1
for n in SunCycle SunSegments SunCycle097 SunCycle090 SunCycle002 SunCycle021 SunCycle038 SunCycle094 SunCycle025 SunCycles;do
  echo "$(date -u +%FT%TZ) checking $n"
  lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$n.olean" "$n.lean"
done
