#!/usr/bin/env python3
"""Regenerate the Lean packets from the TSV and authenticate all registered modules."""
import sys
sys.dont_write_bytecode = True
import argparse
import contextlib
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import io
import os
import re
import subprocess

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import discover
import render

def check_integrity():
    # The companion manifest describes the source files included in the archive.
    for line in (HERE/'SHA256SUMS').read_text().splitlines():
        digest, name = line.split('  ', 1)
        if sha256((HERE/name).read_bytes()).hexdigest() != digest:
            raise ValueError(f'File differs from the archived manifest: {name}')

def registry():
    out = {}
    seen = set()
    for line in (HERE/'verified.tsv').read_text().splitlines()[1:]:
        name, ids, digest, axiom = line.split('\t')
        indices = list(map(int, ids.split(',')))
        if (not re.fullmatch(r'Sieve15R\d{3}', name) or name in out
                or not indices or len(set(indices)) != len(indices)
                or seen.intersection(indices)):
            raise ValueError('Invalid or duplicate registration: ' + name)
        out[name] = (indices, digest, axiom)
        seen.update(indices)
    return out

def write_sources(rows, record, registered_only):
    src = render.source_rows(HERE/'k15.tsv')
    generated = set()
    for n, pos in enumerate(range(0, len(src), render.CHUNK)):
        name = render.module(n)
        if registered_only and name not in record:
            continue
        data = render.render(src, rows, pos).encode()
        if name in record:
            indices, digest, _ = record[name]
            ids = [int(x) for x in re.findall(rb'^public theorem check(\d+) ', data, re.M)]
            if ids != indices or sha256(data).hexdigest() != digest:
                raise ValueError(f'Incorrect declarations or digest in {name}')
        dest = HERE / (name+'.lean')
        if dest.exists():
            if dest.read_bytes() != data:
                raise FileExistsError(f'Existing source conflicts with regenerated data: {dest}')
        else:
            with dest.open('xb') as f:
                f.write(data)
        generated.add(name)
    if not generated.issuperset(record):
        raise ValueError('Missing registered modules: ' + str(sorted(set(record)-generated)))
    print(f'Generated or verified {len(generated)} Lean packet files.', flush=True)
    print(f'Registered modules with matching hashes: {len(record)}.', flush=True)

def replay(record):
    env = os.environ.copy()
    env.update({'LEAN_NUM_THREADS': '1', 'MALLOC_ARENA_MAX': '1'})
    env['LEAN_PATH'] = str(HERE) + os.pathsep + env.get('LEAN_PATH', '')
    modules = ['Sieve15BandData', 'Sieve15Head', 'Sieve15Intervals', 'Sieve15Bridge']
    if (HERE/'Sieve15Final.lean').exists() and sum(len(v[0]) for v in record.values()) != 502:
        raise ValueError('Final join requires all 502 registered local rows.')
    for m in [*modules, *sorted(record), 'Sieve15Final']:
        source = m+'.lean'
        if m in modules[2:]+['Sieve15Final'] and not (HERE/source).is_file():
            continue
        print('Checking', m, flush=True)
        proc = subprocess.run(['lean','-j1','-DautoImplicit=false','-DrelaxedAutoImplicit=false',
                               '-o',m+'.olean',source],cwd=HERE,env=env,
                               stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        if proc.stdout:
            print(proc.stdout, end='', flush=True)
        proc.check_returncode()
        if any(t in proc.stdout for t in ('warning:', 'sorryAx', 'Lean.ofReduce')):
            raise ValueError('Unexpected diagnostic or axiom in ' + m)
        if m in record and record[m][2] not in proc.stdout.splitlines():
            raise ValueError('Last theorem axiom report changed in ' + m)
        if m == 'Sieve15Final' and "'SunFifteen.cover' depends on axioms" not in proc.stdout:
            raise ValueError('Missing final axiom report.')

def main():
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--registered-only', action='store_true',
                        help='write only packet files already checked in this snapshot')
    parser.add_argument('--check', action='store_true',
                        help='also compile the registered files and available bridge and join')
    parser.add_argument('--crosscheck', action='store_true',
                        help='also replay the independent binary-plane arithmetic check')
    parser.add_argument('--cache', type=Path,
                        help='reuse compressed row files in this directory for a quicker rerun')
    opts = parser.parse_args()
    check_integrity()
    record = registry()
    with TemporaryDirectory(prefix='sun-packets-') as tmp:
        rows = opts.cache or Path(tmp)
        print('Constructing length-15 packets.', flush=True)
        with contextlib.redirect_stdout(io.StringIO()):
            discover.main(HERE/'k15.tsv', rows)
        if opts.crosscheck:
            import crosscheck
            crosscheck.main(HERE/'k15.tsv', HERE/'needed15.json', rows)
        write_sources(rows, record, opts.registered_only)
    if opts.check:
        replay(record)

if __name__ == '__main__':
    main()
