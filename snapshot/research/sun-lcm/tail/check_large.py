"""Exact arithmetic used in the explicit large-length proof. Python 3.10+."""
import json
from fractions import Fraction as Q
from math import factorial, isqrt, prod
from pathlib import Path

if not __debug__:
    raise SystemExit('Run without -O so all checks are enabled.')


def verify_primes():
    prime = [False, False]+[True]*16382
    for i in range(2, 128):
        if prime[i]:
            for j in range(i*i, len(prime), i):
                prime[j] = False
    count = 0
    for n, p in enumerate(prime):
        count += int(p)
        if n >= 4096:
            assert 25*count <= 4*n
    print('Prime count bound verified for 4096 through 16383.')
    # Also verify the minimum bound for the small lengths before the
    # exponential estimate of the paper takes over.
    for k in range(3, 64):
        N = k
        for p in range(2, k+1):
            if not prime[p]:
                continue
            q = k
            h = 0
            while q:
                q //= p
                h += q
            N += p**h-1
        assert N+2 <= 1 << k
    print('Minimum at most 2^k - 2 for 3 through 63.')


def verify_ladders():
    data = json.loads(Path(__file__).with_name('dyadic.json').read_text())
    for ell in (12,13,14):
        K = 1 << ell
        e, xs = data[str(K)]
        assert e == 4*(ell+1)
        X = 1 << e
        U = V = 1
        for x in xs:
            assert type(x) is int and x>=2
            u, v = x*x, x*x-1
            assert u*X*V <= v*(X+1)*U
            U *= u
            V *= v
        assert (X+1)*U >= 2*X*V
        assert X<=V<=U and U**20 <= 1 << (7*K)
        assert factorial((K-1)//2) % (U*V << (ell+1)) == 0
        print('Dyadic block',K,'through',2*K-1,'length',len(xs),'U bits',U.bit_length())


def verify_identity():
    A = [2,16,21,25]
    B = [5,14,23,24]
    C = 1210809600
    # As polynomials in Y=X^2, the difference has degree at most three.
    for y in range(4):
        assert prod(y-b*b for b in B)-prod(y-a*a for a in A)==C
    for s in range(1,19):
        x = isqrt(1<<s)+1
        assert 1<<s <= x*x-1 <= 1<<(s+1)
    r = Q(213,200)
    assert (r*r-1)*70**2 >= 625 and r+Q(1,70) < Q(27,25)
    assert Q(27,25)**8 < 2
    for lo,hi,d,lower,root,top in [
        (19,34,6,Q(354,5),Q(168,100),260),
        (35,43,2,Q(280),Q(118,100),568),
        (44,64,1,Q(610),Q(109,100),3500),
    ]:
        assert lower**8 < C << lo
        assert C << hi < top**8
        assert root**8 < 1 << d
        assert r*(root-1)*lower-1>50
    assert r*260+26<=304 and r*568+26<=631
    assert 4*6*10+4*514+12*304+4*631==8468
    assert 8468+2*(r*3500+26)+32 < 2**14-1
    assert 20*64*131 < 7*2**15
    print('Product identity and endpoint estimates verified.')


if __name__=='__main__':
    verify_primes()
    verify_ladders()
    verify_identity()
