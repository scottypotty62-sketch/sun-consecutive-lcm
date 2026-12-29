#!/bin/bash
# Regenerate all .lean input files, verify all available digests, no compilation.
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
tsv="$(realpath "${1:-$src/../../snapshot/research/sun-lcm/small/replay16/k16.tsv}")"
mkdir -p "${2:-$src}"
out="$(cd "${2:-$src}" && pwd)"
tmp="$(mktemp -d "$out/.sieve16-XXXXXXXX")"
trap 'rm -rf -- "$tmp"' EXIT
if [ -n "${SIEVE16_ROWS:-}" ]; then
  rows="$(realpath "$SIEVE16_ROWS")"
else
  rows="$tmp/rows"
  python3 -B "$src/discover.py" "$tsv" "$rows" >"$tmp/discovery.log"
fi
python3 -B "$src/render.py" "$tsv" "$rows" "$tmp" >"$tmp/render.log"
for f in "$src"/*.lean; do
  name="$(basename "$f")"
  if [[ ! "$name" =~ ^Sieve16R[0-9][0-9][0-9]\.lean$ ]]; then
    cp "$f" "$tmp/"
  fi
done
(
  cd "$tmp"
  sha256sum --check --strict "$src/regenerated.sha256"
  awk -F '\t' '$2=="passed" {print $5 "  " $1 ".lean"}' "$src/build.tsv" | sha256sum --check --strict
)
for f in "$tmp"/*.lean; do
  name="$(basename "$f")"
  if [ -e "$out/$name" ] && ! cmp --silent "$f" "$out/$name"; then
    printf 'Refusing to replace a different existing file %s\n' "$out/$name" >&2
    exit 1
  fi
done
for f in "$tmp"/*.lean; do
  name="$(basename "$f")"
  if [ ! -e "$out/$name" ]; then mv "$f" "$out/$name"; fi
done
printf 'Verified all 77 generated sources and every checked module in %s\n' "$out"
