#!/bin/sh
set -eu
cd "$(dirname "$0")"
mkdir -p logs
python3 --version
CXX="${CXX:-g++}"
"$CXX" --version | head -1
"$CXX" -std=c++17 -O3 -Wall -Wextra moments.cpp -lgmpxx -lgmp -o moments
python3 verify.py --fast k20.tsv >logs/k20-fast.log
tail -1 logs/k20-fast.log
