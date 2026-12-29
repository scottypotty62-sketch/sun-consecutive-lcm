#!/bin/sh
set -eu
cd "$(dirname "$0")"
mkdir -p logs
python3 --version
python3 verify.py k17.tsv >logs/k17.log
tail -1 logs/k17.log
