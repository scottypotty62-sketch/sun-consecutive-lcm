#!/bin/bash
# Expanding the retained lists changes no local support calculation.
set -euo pipefail
cd "$(dirname "$0")"
root=${1:-../snapshot/research/sun-lcm}
shift || :
mkdir -p logs tmp
sed 's/if(runs.size()>12)/if(false)/' rows.cpp >tmp/fullrows.cpp
grep -Fq 'if(false)' tmp/fullrows.cpp
g++ -std=c++17 -O3 -march=native -Wall -Wextra -Wformat=2 \
  -D_GLIBCXX_ASSERTIONS -fno-strict-aliasing -I. tmp/fullrows.cpp -o tmp/fullrows
if [[ $# == 0 ]];then set -- 14 15 16 17 18 19 20;fi
for k in "$@";do
  {
    date -u
    sha256sum rows.cpp poly.hpp full.sh tmp/fullrows.cpp "$root"/small/replay*/k"$k"*.tsv
    tmp/fullrows "$root"/small/replay*/k"$k".tsv tmp/r"$k" 1
    sha256sum tmp/r"$k"
    date -u
  } >logs/full"$k".log 2>&1
  tail -3 logs/full"$k".log
  python3 -B -u union.py "$k" 999999 >logs/expanded"$k".log 2>&1 || tail -n 5 logs/expanded"$k".log
  tail -n 2 logs/expanded"$k".log
done
