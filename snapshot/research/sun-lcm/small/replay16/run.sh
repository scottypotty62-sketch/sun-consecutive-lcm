#!/bin/sh
set -eu
cd "$(dirname "$0")"
mkdir -p logs
python3 --version
python3 verify.py k16.tsv >logs/k16.log
tail -1 logs/k16.log
