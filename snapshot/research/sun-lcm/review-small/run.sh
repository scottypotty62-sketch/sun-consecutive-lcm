#!/usr/bin/env bash
# Read the original small/ directory without modifying it. Use any subset of the
# targets after the input path, or give just the input path for a complete replay.
set -euo pipefail
if (( $# == 0 )); then echo 'usage: bash run.sh ../small [prefix early 10 ... 22]' >&2; exit 2; fi
here=$(cd "$(dirname "$0")" && pwd)
src=$(cd "$1" && pwd)
shift
if (( $# == 0 )); then set -- prefix early {10..22}; fi
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
cd "$scratch"
ln -s "$src" input
ln -s "$src/replay21" r21
build(){
  if [[ ! -x "./$1" ]]; then
    "${CXX:-g++}" -O3 -Wall -Wextra -std=c++17 "$2" -lgmpxx -lgmp -o "$1"
  fi
}
for k; do
  case "$k" in
    prefix) python3 "$here/prefix.py" ;;
    early) python3 "$here/early.py" ;;
    10|11|12)
      build direct "$here/direct.cpp"
      ./direct "$k"
      ;;
    13)
      build direct "$here/direct.cpp"
      ./direct 13 <input/replay13/plan.tsv
      ;;
    1[4-9]|2[0-2])
      build intervals "$here/intervals.cpp"
      if [[ "$k" == 21 ]]; then
        cat r21/k21.tsv r21/k21-0*.tsv | ./intervals >"$k.out"
      else
        cat input/replay*/k"$k".tsv | ./intervals >"$k.out"
      fi
      python3 "$here/coverage.py" "$k.out"
      ;;
    *) echo "Unknown target $k" >&2; exit 2 ;;
  esac
done
