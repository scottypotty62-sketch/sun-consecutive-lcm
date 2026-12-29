#!/bin/sh
set -eu
cd "$(dirname "$0")"
mkdir -p logs
python3 --version
for k in 14 15
do
    python3 verify.py "k$k.tsv" >"logs/k$k.log"
    tail -1 "logs/k$k.log"
done
