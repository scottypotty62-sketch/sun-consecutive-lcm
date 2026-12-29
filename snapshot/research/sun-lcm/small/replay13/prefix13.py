#!/usr/bin/env python3
"""Check the initial interval using overlapping translates by divisors of 13!."""
from math import factorial, isqrt, prod

def prefix(k,tail):
    F=factorial(k)
    powers=[]
    for p in range(2,k+1):
        if any(p%d==0 for d in range(2,p)):
            continue
        x=1
        while F%(p*x)==0:
            x*=p
        powers.append(x)
    if prod(powers)!=F:
        raise RuntimeError('Incorrect prime powers')
    free=k-len(powers)
    first=sum(powers)+free
    D=sorted({u for x in range(1,isqrt(F)+1) if F%x==0 for u in [x,F//x]})
    print('k =',k,'prime powers',powers,'minimum',first,'divisors',len(D))
    A=0
    for j in range(free):
        previous=1
        for d in D:
            if d-previous>A+1:
                break
            previous=d
        A+=previous-1
        print('Free slots used',j+1,'last divisor',previous,'largest increment',A)
    if first>2**k-2 or first+A+1<tail:
        raise RuntimeError('Insufficient interval')
    print('Initial interval',first,'to',first+A,'tail starts',tail)

if __name__=='__main__':
    prefix(13,155520000)
