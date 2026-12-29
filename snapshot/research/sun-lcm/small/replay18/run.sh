#!/bin/sh
set -eu
cd "$(dirname "$0")"
mkdir -p logs
python3 --version
python3 verify.py k18.tsv >logs/k18.log
tail -1 logs/k18.log
