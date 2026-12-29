#!/bin/sh
# One CPU. All validation uses integer arithmetic and no network access.
set -eu
cd "$(dirname "$0")"
mkdir -p logs
CXX="${CXX:-g++}"
"$CXX" --version | head -1
python3 --version
python3 prefix13.py >logs/prefix.log
cat logs/prefix.log
"$CXX" -std=c++17 -Wall -Wextra -O3 cover13.cpp -o cover13
./cover13 >logs/run.log
tail -2 logs/run.log
