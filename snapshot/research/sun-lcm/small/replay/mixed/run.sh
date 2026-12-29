#!/bin/sh
set -eu
cd "$(dirname "$0")"
mkdir -p logs
CXX="${CXX:-g++}"
"$CXX" --version | head -1
python3 --version
python3 prefix.py >logs/prefix.log
cat logs/prefix.log
"$CXX" -std=c++17 -Wall -Wextra -O3 cover12.cpp -o cover12
./cover12 >logs/run.log
tail -2 logs/run.log
