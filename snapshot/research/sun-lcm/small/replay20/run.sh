#!/bin/sh
set -eu
cd "$(dirname "$0")"
mkdir -p logs
python3 --version
python3 verify.py k20.tsv >logs/k20.log
tail -1 logs/k20.log
