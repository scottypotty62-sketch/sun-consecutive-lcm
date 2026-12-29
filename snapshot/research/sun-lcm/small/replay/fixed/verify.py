#!/usr/bin/env python3
"""Standalone arithmetic checker for a fixed-slope certificate, using only Python 3.

The search algorithm is deliberately absent. TSV line z+1 fixes a progression
of summands valid for EVERY sufficiently large n congruent to z modulo S*P.
The proof accompanying this checker explains why the tests are sufficient.
"""
from math import lcm, prod, factorial
from argparse import ArgumentParser
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def primes(k):
    return [p for p in range(2,k+1) if all(p%d for d in range(2,p))]


def prefix(k):
    F=factorial(k)
    powers=[]
    for p in primes(k):
        m=1
        while F%(m*p)==0:
            m*=p
        powers.append(m)
    total=k+sum(x-1 for x in powers)
    covered=0
    base=1
    # Each free choice needs only k-j candidates, even for the largest interval.
    for j in range(k-len(powers)):
        menu=[1]+[base*d for d in range(1,k-j+1)]
        require(all(F%x==0 for x in menu),'Nondivisor in prefix menu')
        require(all(b-a<=covered+1 for a,b in zip(menu,menu[1:])),'Prefix gap')
        covered+=max(menu)-1
        base*=k-j
    require(total<=2**k-2,'Proposed initial bound fails')
    print('Compulsory powers',powers)
    print('Minimum',total,'and prefix endpoint',total+covered)
    return total+covered


def forced_tests(k,P):
    # Explicitly enumerate one full congruence cycle; no gcd-based shortcuts.
    L=lcm(P,*range(1,k+1))
    require(L<=1000000,'Cycle too long for this checker')
    tests=[[set() for i in range(k)] for _ in range(P)]
    for p in primes(k-1):
        d=p
        while d*p<=k:
            d*=p
        for R in range(1,L+1):
            hits=0
            for i in range(k):
                if (R+i)%d==0:
                    tests[R%P][i].add(p)
                    hits+=1
            require(hits>0,'No multiple in interval')
    print('Physical start representatives checked for prime conditions',L)
    return tests


def certify(path,k,S,P):
    require(k>=3 and S>0 and P>0,'Bad parameters')
    endpoint=prefix(k)
    start=S*(k-1)
    require(start<=endpoint+1,'Gap before tail')
    caps=[prod(abs(j-i) for j in range(k) if j!=i) for i in range(k)]
    tests=forced_tests(k,P)
    starts=set()
    T=0
    with path.open() as f:
        for z in range(S*P):
            row=[int(x) for x in next(f).split()]
            require(len(row)==k+1,('Bad row',z))
            R,*cs=row
            require(0<=R<P and sum(cs)==S and min(cs)>0,('Bad slope',z))
            starts.add(R)
            for i,(c,h) in enumerate(zip(cs,caps)):
                require(h%c==0,('Coefficient not a divisor',z,i,c,h))
                for p in tests[R][i]:
                    require((h//c)%p!=0,('Failed prime condition',z,i,p))
            t=sum(i*c for i,c in enumerate(cs))
            require((S*R+t-z)%(S*P)==0,('Bad residue',z,R,t))
            T=max(T,t)
            # Also directly check each first representative at and above the tail.
            n=start+(z-start)%(S*P)
            r=(n-t)//S
            xs=[c*(r+i) for i,c in enumerate(cs)]
            require(r>0 and sum(xs)==n and lcm(*xs)==prod(range(r,r+k)),('Bad LCM or sum',z))
        require(not f.read().strip(),'Extra certificate rows')
    require(T<start,'Insufficient tail bound')
    print('Classes checked',S*P,'and direct LCM checks',S*P)
    print('Starts used',len(starts),sorted(starts))
    print('Maximum moment',T,'tail starts',start)
    print('Certificate valid for k =',k)


if __name__=='__main__':
    a=ArgumentParser(description=__doc__)
    a.add_argument('k',type=int); a.add_argument('S',type=int)
    a.add_argument('P',type=int); a.add_argument('file',type=Path)
    args=a.parse_args()
    certify(args.file,args.k,args.S,args.P)
