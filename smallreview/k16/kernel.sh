#!/bin/bash
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
tsv="$(realpath "${1:-$src/../../snapshot/research/sun-lcm/small/replay16/k16.tsv}")"
work="${2:-replay}"
mkdir "$work"
cd "$work"
cp "$src"/*.lean .
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
export LEAN_NUM_THREADS=1
export MALLOC_ARENA_MAX=1
python3 -B "$src/discover.py" "$tsv" rows >discovery.log
while IFS=$'\t' read -r name status elapsed peak hash; do
  [[ "$status" == passed ]] || continue
  if [[ "$name" =~ ^Sieve16R([0-9]+)$ ]]; then
    n=$((10#${BASH_REMATCH[1]}))
    python3 -B "$src/render.py" "$tsv" rows . "$n" "$n"
  fi
  printf '%s  %s.lean\n' "$hash" "$name" | sha256sum --check
  lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$name.olean" "$name.lean" 2>&1 | tee "$name.log"
  if grep -Eq 'error:|warning:|sorryAx|Lean.ofReduce' "$name.log"; then exit 1; fi
done <"$src/build.tsv"
