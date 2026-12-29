#!/bin/sh
set -eu
cd "$(dirname "$0")"
mkdir -p logs
python3 --version
python3 verify.py k21.tsv >logs/k21.log
tail -1 logs/k21.log
