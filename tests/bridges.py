#!/usr/bin/env python3
"""Fresh deterministic tests of the common lemmas in the Sun LCM manuscript.
Use with Python 3.10+. No imports from the manuscript or prior verifiers.
These finite tests do not certify any statement quantified over all integers."""
import math as m
from collections import Counter
from itertools import combinations
from random import Random

if not __debug__:
    raise SystemExit("Assertions must be enabled")
stats=Counter()
rng=Random(507228)
def valuation(x,p):
    assert x and p>1
    v=0
    while x%p==0:
        x//=p
        v+=1
    return v
def primes(n):
    return [p for p in range(2,n+1) if all(p%d for d in range(2,m.isqrt(p)+1))]
def G(k):
    """Compute the prime-powers version two ways and test sharpness on 1..k."""
    M=m.factorial(k-1)
    H=k//2
    hL=m.lcm(*range(1,H+1))
    g=m.gcd(M,k*M//hL)
    assert g==M//(hL//m.gcd(k,hL))
    assert g==m.gcd(M,*(k*M//h for h in range(1,H+1)))
    b,d=1,k*M//m.lcm(*range(1,k+1))
    for p in primes(k-1):
        v=p
        while v<k:
            b*=p**max(1,k//v-1)
            if 2*v>k:d*=p
            v*=p
    assert b==d==g and g%m.factorial((k-1)//2)==0
    assert g%m.lcm(*range(1,k))==0
    return g

def band(k):
    f=m.factorial(k)
    powers={p:p**valuation(f,p) for p in primes(k)}
    lo=k+sum(q-1 for q in powers.values())
    hi=sum(f//m.factorial(j) for j in range(k))
    assert 0<lo<=2**k-2<=f<=hi
    L=U=0
    ys=[]
    for j in range(k,0,-1):
        P=f//m.factorial(j)
        h=powers.get(j+1,1)
        assert P%h==0
        assert h<=P<=U-L+1
        assert all(f%(a*P)==0 for a in range(1,j+1))
        L+=h
        U+=j*P
        ys.append((j,P,h,L,U))
    assert (L,U)==(lo,hi)
    # Reconstruct a tuple from each chosen target, going backwards.
    tests=range(lo,hi+1) if k<=7 else [lo,lo+1,f,hi,hi-1,2**k-2]+[rng.randrange(lo,hi+1) for _ in range(4)]
    for n in tests:
        y=n
        a=[]
        for j,P,h,L,U in reversed(ys):
            w=y-L+h
            v=max(h,min(j,w//P)*P)
            assert h<=v<=w
            y-=v
            a.append(v)
        assert y==0 and min(a)>0 and m.lcm(*a)==f and sum(a)==n and len(a)==k
        stats['band_tuples']+=1
    stats['band_lengths']+=1

def run(k,r,g,ps,A,M):
    terms=range(r,r+k)
    prod=m.prod(terms)
    assert prod%(M*k)==0
    D=[m.gcd(prod//a,M) for a in terms]
    assert all(d%a==0 for d,a in zip(D,A))
    assert M%m.prod(M//d for d in D)==0
    fixed=set()
    low=[1]*k
    for p in ps:
        exps=[valuation(x,p) for x in terms]
        best=max(exps)
        winners=[j for j,v in enumerate(exps) if v==best]
        if len(winners)==1:fixed.add(winners[0])
        for j in winners:
            assert valuation(A[j],p)==sum(exps)-best==valuation(D[j],p)
            stats['maximizers']+=1
        chosen=rng.choice(winners)
        low[chosen]*=p**valuation(A[chosen],p)
    for j,d in enumerate(D):
        if j not in fixed:
            assert d%g==0
            stats['free_sites']+=1
    assert m.lcm(*(a*b for a,b in zip(terms,low)))==prod
    stats['blocks']+=1
    if k<=20 and r<=60:
        c=[rng.choice([d,a,b]) for d,a,b in zip(D,A,low)]
        xs=[a*b for a,b in zip(terms,c)]
        assert m.lcm(*xs)==prod
        sh=m.lcm(*c)*m.lcm(*range(1,k))
        ys=[(a+sh)*b for a,b in zip(terms,c)]
        assert m.lcm(*ys)==m.prod(a+sh for a in terms)
        for i,j in combinations(range(k),2):
            assert m.gcd(xs[i],xs[j])==m.gcd(ys[i],ys[j])
            stats['shift_pairs']+=1

def main():
    last=1
    for k in range(2,514):
        g=G(k)
        assert g%last==0
        last=g
        stats['G_lengths']+=1
        if 3<=k<=96:band(k)
        if k>100 and k not in (127,128,129,191,192,193,255,256,257,511,512,513):continue
        A=[m.factorial(i)*m.factorial(k-1-i) for i in range(k)]
        M=m.factorial(k-1)
        ps=primes(k-1)
        starts=set([1,2,3,k-1,k,k+1,10**45-3,k**10-1,3**64-k//2,2**128-k//2])
        if k<=28: starts.update(range(1,501))
        if 29<=k<=100:starts.update(range(1,40))
        starts.update(rng.randrange(1,2**200) for _ in range(3))
        for r in sorted(starts):run(k,r,g,ps,A,M)
    print("PASS",dict(sorted(stats.items())))
if __name__=="__main__":
    main()
