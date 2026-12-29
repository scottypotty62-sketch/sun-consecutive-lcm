#!/bin/bash
# Rebuild all independent arithmetic evidence serially. Reports PASS only
# after checking the final residue test for every length.
set -euo pipefail
cd "$(dirname "$0")"
TOP=${1:-../snapshot/research/sun-lcm}
mkdir -p tmp logs
(cd "$TOP" && sha256sum --check --quiet -) < INPUTS.sha256
for exe in rows mixed;do
  g++ -std=c++17 -O3 -march=native -Wall -Wextra -Wformat=2 \
     -D_GLIBCXX_ASSERTIONS -fno-strict-aliasing "$exe.cpp" -o "tmp/$exe"
done
python3 -B -u early.py |tee logs/early.log
python3 -B -u grids.py "$TOP" |tee logs/grids.log
for k in 10 11 12 13;do
   tmp/mixed "$k" "$TOP/small/replay13/plan.tsv" >"logs/mixed$k.log" 2>&1
   grep "^PASS $k$" "logs/mixed$k.log"
done
bash full.sh "$TOP" 14 15 16 17 18 19
for k in 14 15 16 17 18 19;do
   grep -q "^PASS $k " "logs/expanded$k.log"
done
{
  date -u
  sha256sum rows.cpp poly.hpp full.sh tmp/fullrows.cpp "$TOP"/small/replay20/k20.tsv
  tmp/fullrows "$TOP"/small/replay20/k20.tsv tmp/r20 1
  sha256sum tmp/r20
  date -u
} >logs/full20.log 2>&1
bash compact.sh 20
bash run_rows.sh "$TOP" 21 22
for k in 21 22;do
   python3 -B -u union.py "$k" 2 >"logs/union$k.log" 2>&1
   tail -2 "logs/union$k.log"
done
python3 -B -u sample.py "$TOP" |tee logs/sample.log
python3 -B -u uniontest.py |tee logs/uniontest.log
echo 'PASS all arithmetic checks for lengths 3 through 22'
