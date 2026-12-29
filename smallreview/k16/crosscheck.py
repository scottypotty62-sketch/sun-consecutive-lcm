"""Recheck the local arithmetic without using the packet's panel data.

Call as python3 crosscheck.py k16.tsv needed16.json rows. Requires Python 3.10+.
The third argument contains one gzip-compressed packet per selected row.
The only external data are these packets and the original interval demands.
"""
from ast import literal_eval
from gzip import decompress
from json import loads
from math import factorial, gcd
from pathlib import Path
import sys

def power_part(x, p):
    y = 1
    while x % p == 0:
        y *= p
        x //= p
    return y

def guard(k, period, r, caps):
    require = [1] * k
    for p in range(2, k):
        if any(p % f == 0 for f in range(2, p)):
            continue
        h = p
        while p*h <= k:
            h *= p
        for i in range(k):
            if (r+i) % gcd(period, h) == 0:
                require[i] *= power_part(caps[i], p)
    return require

def plus(a, mask, c):
    # Add c to exactly the coordinates in mask. Plane j holds their jth bit.
    while c:
        b = c & -c
        j = b.bit_length() - 1
        carry = mask
        while carry:
            if j >= len(a):
                a.extend([0] * (j+1-len(a)))
            carry, a[j] = carry & a[j], carry ^ a[j]
            j += 1
        c -= b

def verify_group(data, step, base, valid, used):
    amount, start, n, _, demand, sites = data
    assert start >= 0 and n > 0 and demand > 0 and demand.bit_length() <= n
    total, weight = [], []
    for i, xs, columns in sites:
        assert 0 <= i < len(base) and i not in used
        used.add(i)
        # Split sets of requested moments by successively reading a selector bit.
        classes = [demand]
        for col in columns:
            assert col >= 0
            classes = [child for m in classes for child in (m & ~col, m & col)]
        for j, mask in enumerate(classes):
            if not mask:
                continue
            x = xs[j] if j < len(xs) else 0
            assert x >= 0 and valid(i, base[i]+step*x)
            plus(total, mask, x)
            plus(weight, mask, i*x)
    for j in range(max(len(total), amount.bit_length())):
        got = total[j] if j < len(total) else 0
        assert got == (demand if (amount >> j) & 1 else 0)
    # Check the expected binary pattern of the consecutive integers start + y.
    for j in range(max(len(weight), (start+n-1).bit_length())):
        d = 1 << j
        run = ((1 << d)-1) << d
        while run.bit_length() < start+n:
            run |= run << run.bit_length()
        got = weight[j] if j < len(weight) else 0
        assert got == demand & (run >> start)
    return amount, demand << start

def combine(low, high, q, targets):
    # For each low moment h q + a retain the possible shifts h for residue a.
    # Process classes of residues sharing the same shift list. No panel input.
    full = (1 << q) - 1
    parts = [(full, 0)]
    j = 0
    while low:
        column = low & full
        fresh = []
        for mask, hits in parts:
            if mask & ~column:
                fresh.append((mask & ~column, hits))
            if mask & column:
                fresh.append((mask & column, hits | (high << j)))
        parts = fresh
        j += 1
        low >>= q
    assert sum(m.bit_count() for m,_ in parts) == q
    assert all((hits & targets) == targets for _,hits in parts)

def row(data, lines, idx, k, p, T, caps, spans):
    raw = decompress((data / f'row{idx}.gz').read_bytes()).decode()
    prefix = f'noncomputable def packet{idx} : Packet := '
    assert raw.startswith(prefix)
    body = raw[len(prefix):].split('\ntheorem ', 1)[0]
    r,s,q,base,low,high,_,_,stated = literal_eval(body.replace('⟨','(').replace('⟩',')'))
    rr,qq,_,_,ss = map(int, lines[idx].split())
    assert (r,s,q) == (rr,ss,qq) and stated == list(map(tuple, spans))
    assert 0 <= r < p and 0 < s <= factorial(k-1) and T % (s*p) == 0
    assert q > 0 and len(base) == k
    required = guard(k,p,r,caps)
    assert guard(k,p,(1-r-k) % p,caps) == required[::-1]

    def valid(i, x):
        return x > 0 and caps[i] % x == 0 and x % required[i] == 0

    assert all(valid(i,x) for i,x in enumerate(base))
    used = set()
    t, a = verify_group(low,1,base,valid,used)
    h, b = verify_group(high,q,base,valid,used)
    assert sum(base)+t+q*h == s
    w = sum(i*x for i,x in enumerate(base))
    targets = 0
    for u, v in spans:
        assert w <= u < v and (u-w) % q == (v-w) % q == 0
        targets |= ((1 << ((v-u)//q))-1) << ((u-w)//q)
    combine(a,b,q,targets)
    return r,s,a.bit_count()+b.bit_count()

def main(source, requested, folder):
    assert __debug__, 'Run without -O.'
    lines = Path(source).read_text().splitlines()
    k,p,M = map(int, lines[0].split())
    T = p*M
    assert p > 0 and T > 0
    wanted = loads(Path(requested).read_text())
    caps = [factorial(i)*factorial(k-1-i) for i in range(k)]
    copies, count, moments = [], 0, 0
    for j, idx in enumerate(sorted(map(int,wanted)),1):
        spans = wanted[str(idx)]
        try:
            r,s,z = row(Path(folder),lines,idx,k,p,T,caps,spans)
        except Exception as e:
            raise ValueError(f'Row {idx} failed') from e
        moments += z
        m = s*p
        for u,v in spans:
            count += 1
            a,b = r*s+u, r*s+v
            width = min(b-a,m)
            for x in (a % m, (1-b) % m):
                for y in range(x-m,T,m):
                    if y+width > 0:
                        copies.append((y,y+width))
        if j % 100 == 0:
            print('Rechecked',j,'rows.',flush=True)
    end = 0
    for x,y in sorted(copies):
        assert x <= end, (end,x)
        end = max(end,y)
    assert end >= T
    print('Length',k,'| rows',len(wanted),'| half-open intervals',count)
    print('Selected moments rechecked across both groups',moments)
    print('Entire residue range covered at period',T)

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    main(*sys.argv[1:])
