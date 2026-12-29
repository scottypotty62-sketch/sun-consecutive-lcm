#!/bin/sh
set -eu
cd "$(dirname "$0")"
mkdir -p logs
python3 --version
python3 verify.py k19.tsv >logs/k19.log
tail -1 logs/k19.log
