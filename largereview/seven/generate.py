"""Backward integral-cap search using only seven cyclic rows."""
import os
import sys
import json
from pathlib import Path
from math import factorial, prod

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
os.environ['SUN_LCM'] = str(HERE)
from schedules import Metadata, PP, cd
from certificates import read_finite

IDS = {2, 21, 25, 38, 90, 94, 97}
TESTS = [t for t in read_finite(False) if abs(t[-1]) in IDS]

def capacity(m, j, defects):
    if j >= m.s:
        return m.interior
    degree = m.L-m.pi-j
    lo, hi = 1, 1 << cd(defects.bit_length(), degree)
    while hi-lo > 1:
        mid = (lo+hi)//2
        if mid**degree >= defects:
            hi = mid
        else:
            lo = mid
    return max(m.basic, m.M//max(m.k, hi))

def actions(m, g, j, limit):
    result = []
    f = 10 if j+1 < m.s else cd(4*m.k, g) if j < m.s else 2
    for x, u, v, Q, row in TESTS:
        if m.G % (Q << m.t):
            continue
        # The direct denominator now uses the full interval [V, 2V].
        if row > 0:
            u = (u+1)//2
        else:
            v = 2*((v//2+1)//2)
        if j < m.s and x < 60*(f-1):
            continue
        if j >= m.s and x*(g+2*(j-m.s)) < 16*m.k:
            continue
        low = max((32 if j < m.s else 16)*v, cd(2*x, f-1))
        high = limit//u
        if low <= high:
            result.append((x, f, row, low, high))
    return sorted(result, key=lambda t:t[0])

def predecessors(good, rules, stop):
    intervals = [(0, stop)]
    for x, f, _, low, high in rules:
        for lo, hi in good:
            left = max(low, cd(x*lo, f))
            right = min(high, (x*(hi+1)-1)//f)
            if left <= right:
                intervals.append((left, right))
    merged = []
    for lo, hi in sorted(intervals):
        if not merged or lo > merged[-1][1]+1:
            merged.append([lo, hi])
        else:
            merged[-1][1] = max(merged[-1][1], hi)
    return merged

def plan(m, s, g, defects):
    m.s = s
    pairs = (m.k-m.pi-2*s-8+1-g)//2
    if s > m.L-m.pi or 4 > m.k//2-m.pi-2*s or pairs < 1:
        return None
    caps = [capacity(m,j,defects) for j in range(s+1)]
    rules = [actions(m,g,j,caps[min(j,s)]) for j in range(s+pairs)]
    history = [[(0,m.N)]]
    for choices in reversed(rules):
        history.append(predecessors(history[-1], choices, m.N))
    history.reverse()
    paths = []
    for d in [1,2,4,8,16]:
        A = m.S0//d
        if not any(lo <= A <= hi for lo,hi in history[0]):
            return None
        path = []
        for j, choices in enumerate(rules):
            if A <= m.N:
                break
            for x, f, index, low, high in choices:
                if low <= A <= high and any(lo <= f*A//x <= hi for lo,hi in history[j+1]):
                    path.append((index,f))
                    A = f*A//x
                    break
            else:
                raise ArithmeticError((m.k,d,j,A))
        if A > m.N:
            raise ArithmeticError('failed to reach a terminal state')
        paths.append(path)
    return dict(s=s, g=g, radices=m.beta, caps=caps, star=m.S0, paths=paths)

def search(k):
    m = Metadata(k)
    defects = prod(p**((m.L-1)//q) for q,p in PP if q < m.L and k%q)
    for s in sorted({3,m.s,4,5,6,7,8,9}):
        for g in [2,3,1,4]:
            result = plan(m,s,g,defects)
            if result:
                return result
    raise ValueError(f'no plan found for k={k}')

if __name__ == '__main__':
    out = Path(sys.argv[1]) if len(sys.argv)>1 else Path('replay.json')
    records = {k:search(k) for k in range(50,301)}
    out.write_text(json.dumps(records))
    print('Wrote',len(records),'lengths.')
