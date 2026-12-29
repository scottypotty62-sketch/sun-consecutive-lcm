#!/bin/bash
set -eu
cd "$(dirname "$0")"
root=${1:-../snapshot/research/sun-lcm}
shift || :
if [[ $# == 0 ]];then set -- 14 15 16 17 18 19 20 21 22;fi
mkdir -p logs tmp
for k in "$@";do
  {
    date -u
    sha256sum rows.cpp poly.hpp "$root"/small/replay*/k"$k"*.tsv
    tmp/rows "$root"/small/replay*/k"$k".tsv tmp/r"$k" 1
    sha256sum tmp/r"$k"
    date -u
  } >logs/k"$k".log 2>&1
  tail -3 logs/k"$k".log
done
