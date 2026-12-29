#!/usr/bin/env bash
# Arithmetic checks only. All outputs go to a fresh temporary directory.
# Run from an unpacked copy. Requires Python 3.10+, GNU coreutils, g++ and GMP.
set -euo pipefail
cd "$(dirname "$0")"
case "$#" in 0|1) ;; *) echo 'Usage: bash run_all.sh [all|3-13|14-20|21|22|23-49|50+|examples|gmp]' >&2; exit 2;; esac
mode=${1:-all}
case "$mode" in all|3-13|14-20|21|22|23-49|50+|examples|gmp) ;; *) echo 'Unknown selection' >&2; exit 2;; esac
if [[ -f SHA256SUMS ]]; then sha256sum --quiet --check SHA256SUMS; fi
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
python3 -c 'import sys; assert __debug__ and sys.version_info >= (3,10)'
D=$(mktemp -d)
trap 'rm -rf -- "$D"' EXIT
cp -R small integer intermediate tail "$D/"
cd "$D"
stamp(){ printf '\n--- %s (%s) ---\n' "$*" "$(date -u +%FT%TZ)"; }
check_small(){
  local id=$1
  stamp "Lengths $id"
  (
    if [[ "$id" == 10-12 ]]; then cd small/replay; else cd "small/replay$id"; fi
    if [[ -f run-fast.sh ]]; then sh run-fast.sh; else sh run.sh; fi
  )
}
if [[ $mode == all || $mode == 3-13 ]]; then
  for id in 3-9 10-12 13; do check_small "$id"; done
fi
if [[ $mode == all || $mode == 14-20 ]]; then
  for id in 14-15 16 17 18 19 20; do check_small "$id"; done
fi
if [[ $mode == all || $mode == 21 ]]; then check_small 21; fi
if [[ $mode == all || $mode == 22 ]]; then check_small 22; fi
if [[ $mode == all || $mode == 23-49 ]]; then
  for group in integer intermediate; do
    stamp "$group descent and direct four-site check"
    (cd "$group"; python3 verify.py; g++ -std=c++17 -O3 direct.cpp -o direct; ./direct)
  done
fi
if [[ $mode == all || $mode == '50+' ]]; then
  stamp 'Lengths 50 to 4095 and supporting inequalities for larger lengths'
  (cd tail; python3 check.py; python3 check_large.py)
fi
if [[ $mode == examples ]]; then
  for group in integer intermediate; do
    stamp "$group witnesses"
    (cd "$group"; python3 witnesses.py)
  done
fi
if [[ $mode == gmp ]]; then
  stamp 'Alternative cyclic gap verification'
  (cd tail; g++ -std=c++17 -O3 check_gaps.cpp -o gap -lgmpxx -lgmp; python3 check.py --binary "$PWD/gap")
fi
stamp "PASS $mode"
