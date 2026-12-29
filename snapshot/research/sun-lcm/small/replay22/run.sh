#!/bin/sh
set -eu
cd "$(dirname "$0")"
mkdir -p logs
python3 --version
python3 verify.py k22.tsv >logs/k22.log
tail -1 logs/k22.log
