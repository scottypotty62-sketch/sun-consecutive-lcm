#!/bin/sh
# Run both discovery and independent verification without network access.
set -eu
cd "$(dirname "$0")"
sh fixed/run.sh
sh mixed/run.sh
