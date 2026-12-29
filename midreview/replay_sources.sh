#!/usr/bin/env bash
# Regenerate the intermediate proof data in an isolated directory.
set -euo pipefail
cd "$(dirname "$0")"
src="$PWD"
sha256sum --check --quiet SHA256SUMS
work="$(mktemp -d)"
trap 'rm -rf -- "$work"' EXIT
cp -R inputs ./*.json ./*.out short14 short15 ./*.py required.tsv "$work/"
cd "$work"
python3 -B -c 'if not __debug__: raise RuntimeError("Enable Python assertions")'
python3 -B gen_data.py
python3 -B gen_checks.py
for k in 17 18 19 20; do python3 -B gen_terminal.py "$k"; done
python3 -B gen_profile.py 35
python3 -B gen_net.py 35 12
python3 -B uppers.py
python3 -B gen_fields.py
python3 -B gen_rows.py
python3 -B gapgen17.py 17 10 3
python3 -B gen17sectors.py
python3 -B gen17support.py
python3 -B gen17routes.py
python3 -B gen18support.py
python3 -B gen18routes.py
for k in 14 15; do
    python3 -B select_bands.py "$k"
    python3 -B gen_bands.py "$k"
    python3 -B gen_cover.py "$k"
done
python3 -B audit_routes.py > audit_routes.log
for file in needed14.json steps14.json needed15.json steps15.json audit_routes.log; do
    cmp "$file" "$src/$file"
done
python3 -B - "$src" <<'PY'
from pathlib import Path
from sys import argv
folder = Path(argv[1])
names = sorted(p.name for p in Path.cwd().glob("Sun*.lean"))
assert names == (folder/"generated-sources.txt").read_text().split()
matched = 0
for filename in names:
    supplied = folder/"lean"/filename
    if supplied.exists():
        assert supplied.read_bytes() == Path(filename).read_bytes(), filename
        matched += 1
print(f"Regenerated {len(names)} Lean sources and matched all {matched} supplied in this checkpoint.")
print("The selected interval data and the numerical schedule audit also matched.")
PY
