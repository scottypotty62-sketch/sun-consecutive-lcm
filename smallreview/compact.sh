#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p logs tmp
g++ -std=c++17 -O3 -march=native -Wall -Wextra -Wformat=2 \
    -D_GLIBCXX_ASSERTIONS -fno-strict-aliasing prune.cpp -o tmp/prune
for k in "$@";do
   cap=0
   if [[ $k -ge 21 ]];then cap=2;fi
   { sha256sum prune.cpp poly.hpp "tmp/r$k"
     tmp/prune "tmp/r$k" "tmp/short$k" "$cap"
     sha256sum "tmp/short$k"
   } >"logs/prune$k.log" 2>&1
   tail -n 2 "logs/prune$k.log"
   python3 -B -u compact.py "$k" >"logs/compact$k.log" 2>&1
   tail -n 2 "logs/compact$k.log"
done
