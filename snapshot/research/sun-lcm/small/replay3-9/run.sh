#!/bin/sh
set -eu
python3 verify.py >verify.log
cat verify.log
