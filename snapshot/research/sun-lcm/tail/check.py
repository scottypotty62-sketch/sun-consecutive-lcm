"""Exact replay for the finite range. Run without -O. No search files needed."""
import argparse
import json
import subprocess
import sys
from math import comb, factorial, isqrt, lcm, prod
from pathlib import Path

if not __debug__:
    raise SystemExit("Run without -O so all checks are enabled.")
HERE = Path(__file__).resolve().parent
LIMIT = 4096
LAMBDA = lcm(*range(1, 32))


def primes(n):
    return [p for p in range(2, n + 1) if all(p % d for d in range(2, isqrt(p)+1))]


P = primes(LIMIT)


def gap_python(row):
    X, e, a, b, factors = row
    divisors = [1]
    for p, exponent in zip(factors[::2], factors[1::2]):
        divisors = [v*p**j for j in range(exponent+1) for v in divisors]
    mantissas = sorted(d << (b-d.bit_length()) for d in divisors if a < d.bit_length() <= b)
    assert mantissas
    mantissas.append(2*mantissas[0])
    prev = mantissas[0]
    for x in mantissas[1:]:
        assert (x-prev)*X <= prev
        prev = x


def read_nets(binary):
    data = json.loads((HERE / 'nets.json').read_text())
    nets, lines = [], []
    for number, row in enumerate(data):
        if len(row) == 2:
            e, pairs = row
            assert isinstance(e, int) and 2 <= e <= 64 and len(pairs) % 2 == 0
            U, V, X = 1, 1, 1 << e
            for u, v in zip(pairs[::2], pairs[1::2]):
                assert type(u) is int and type(v) is int and u >= v > 0
                assert u*X*V <= v*(X+1)*U
                U *= u
                V *= v
            assert (X+1)*U >= 2*X*V
            nets.append((X,U,V,U*V,number))
        else:
            X,e,a,b,factors = row
            assert all(type(z) is int for z in (X,e,a,b,*factors))
            assert X > 1 and 0 <= a < b and factors and len(factors)%2 == 0
            assert all(p%2 and p>=3 for p in factors[::2]) and min(factors[1::2]) > 0
            F = prod(p**j for p,j in zip(factors[::2], factors[1::2]))
            U = (F+(1<<a)-1) >> a
            V = 1 << b
            nets.append((X,U,V,F << (b-a),number))
            nets.append((X,V,2*U,F << (b-a),number))
            lines.append(' '.join(map(str,[number,e,a,b,*factors])))
            if not binary:
                gap_python(row)
    if binary:
        command = [str(Path(binary).resolve())]
        r = subprocess.run(command, input='\n'.join(lines)+'\n', text=True,
                           stdout=subprocess.PIPE, check=True)
        results = r.stdout.splitlines()
        assert len(results) == len(lines)
        for line, result in zip(lines, results):
            guarantee, actual = result.split(' ',1)
            assert actual == line
            assert int(guarantee) >= data[int(line.split()[0])][0]
    print('Cyclic divisor nets:', len(lines), 'Ratio ladders:', len(data)-len(lines), flush=True)
    return sorted(nets, key=lambda q: (-q[0],q[1],q[2]))


def first_pairs(k,L,s,pi,M,ps):
    """Lower bounds on D_i for each of the s ranked exterior pairs."""
    assert L >= pi+s and 100*L <= 39*k
    E = 1
    for p in ps:
        q = p
        while q < k:
            rem = k % q
            if 0 < rem < L:
                E *= p**((L-1-rem)//q)
            q *= p
    base = M//comb(k-1,L-1)
    if k >= 160:
        # The same defect bound is usable uniformly for all s ranks.
        d = k**8
        if d**(L-pi-s+1) >= E:
            return [max(base,M//d)] * s
    result = []
    for i in range(s):
        count = L-pi-i
        low, high = 1, 1 << ((E.bit_length()+count-1)//count)
        while low < high:
            mid = (low+high)//2
            if mid**count < E:
                low = mid+1
            else:
                high = mid
        assert low**count >= E
        result.append(max(base, M//max(k,low)))
    return result


def radix(k, G, m):
    H = k//2
    W = lcm(*range(1,k))
    assert G%W == 0
    T = 1
    for i in range(m):
        if i==m-1:
            b = k-1
            cap = b
        else:
            b = next(b for b in range(H,0,-1) if G//(T*W)%b==0)
            cap = 2*b-1
        assert b >= 2 and cap < k and G%(T*W)==0
        T *= b
    assert b < k
    return T


def parameters(k,M,period,ps,v2):
    H = k//2
    G = (M*k)//period
    assert M*k == G*period
    # At unassigned sites an isolated multiple of p^a cannot disappear.
    for p in ps:
        q = p
        while q < k:
            if 2*q>k:
                G *= p
            q *= p
    assert M%G == 0
    B = 1 << k.bit_length()
    assert k < B <= 2*k and B%32 == 0
    h = H-1-B//32
    assert h > 0
    pi = len(ps)
    C = max(M//comb(k-1,h),M>>v2)
    s, m, g, L = max(3,k//18), 4, (3 if k==53 else 2), 39*k//100
    T = radix(k,G,m)
    floor = 32*31*(k+3*T+C+pi*isqrt(M))
    S0 = ((floor+LAMBDA-1)//LAMBDA)*LAMBDA
    assert S0 <= M
    J = (k-pi-2*s-2*m-g+1)//2
    assert m <= H-pi-2*s and s>=1 and g>=1 and J>=1
    assert k-pi-2*s-2*m >= 2*J+g-1
    ranks = first_pairs(k,L,s,pi,M,ps)
    return (S0,T,G,s,m,g,J,ranks,M//comb(k-1,H))


def run(nets, start=50, end=LIMIT-1, trace=False):
    times = end.bit_length()
    M = factorial(start-1)
    period = lcm(*range(1,start))
    used = set()
    verified = set()
    max_steps = 0
    least_unused = 10**9
    for k in range(start,end+1):
        period = lcm(k,period)
        ps = [p for p in P if p<k]
        v2 = k-1-(k-1).bit_count()
        S0,T,G,s,m,g,J,ranks,nested = parameters(k,M,period,ps,v2)
        # A divisibility check made with 2^times works also at all larger
        # k in the range, as every exponent in the common divisor G is nondecreasing.
        t = (k-1).bit_length()
        choices = []
        for X,U,V,need,number in nets:
            if number not in verified:
                if G%(need<<times)==0:
                    verified.add(number)
                elif G%(need<<t):
                    continue
            choices.append((X,U,V,number))
        tail = (T-2)//(2*k)
        for group in (1,2,4,8,16):
            A = S0//group
            for step in range(s+J):
                if step < s:
                    D = ranks[step]
                    f = 16 if step+1<s else (4*k+g-1)//g
                    minimum = 60*(f-1)
                    scale = 32
                else:
                    D = nested
                    f = 2
                    width = g+2*(step-s)
                    minimum = (16*k+width-1)//width
                    scale = 16
                for X,U,V,number in choices:
                    if X<minimum or A<scale*V or (A<2*X and A*(f-1)<2*X):
                        continue
                    bits = A.bit_length()+U.bit_length()
                    if bits>D.bit_length()+1 or (bits>=D.bit_length() and A*U>D):
                        continue
                    break
                else:
                    raise AssertionError(('no net',k,group,step,s,J,A.bit_length()))
                used.add(number)
                A = (A*f)//X
                if trace:
                    print(k,group,step,number,X,U,V,A)
                if A<=tail:
                    max_steps = max(max_steps,step+1)
                    least_unused = min(least_unused,s+J-step-1)
                    break
            assert A<=tail, ('short by steps',k,group,A.bit_length(),tail.bit_length())
        if k in (50,54,62,79,99,127,159,255,511,1023,2047,4095,end):
            print('Checked through',k,'longest schedule',max_steps,'minimum spare pairs',least_unused,flush=True)
        M *= k
    print('PASS',start,'through',end,'inclusive.',len(used),'nets used.')
    return used


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--binary',help='Optional path to the compiled C++ cyclic gap checker')
    parser.add_argument('--trace',action='store_true',help='Print each integer cap update')
    args = parser.parse_args()
    run(read_nets(args.binary),trace=args.trace)
