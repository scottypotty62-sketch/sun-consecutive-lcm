#!/bin/sh
# Build each residue certificate anew and check it with an independent verifier.
set -eu
cd "$(dirname "$0")"
mkdir -p logs
CXX="${CXX:-g++}"
"$CXX" --version | head -1
python3 --version
"$CXX" -std=c++17 -O3 -Wall -Wextra -pedantic search.cpp -o search
./search 10 k10.tsv >logs/search10.log
tail -1 logs/search10.log
python3 verify.py 10 7560 60 k10.tsv >logs/verify10.log
cat logs/verify10.log
./search 11 k11.tsv >logs/search11.log
tail -1 logs/search11.log
python3 verify.py 11 32400 60 k11.tsv >logs/verify11.log
cat logs/verify11.log
sha256sum k10.tsv k11.tsv
