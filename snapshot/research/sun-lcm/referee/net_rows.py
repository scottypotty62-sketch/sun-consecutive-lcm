"""Emit checked ratio ladders and cyclic specifications for the independent GMP scan."""
from fractions import Fraction
from math import prod,isqrt,gcd
import json
from pathlib import Path
rows=json.loads(Path("tail/nets.json").read_text())
for row in rows:
    if len(row)==2:
        e,pairs=row
        assert e>=2 and len(pairs)%2==0
        X=1<<e
        U=V=1
        cover=Fraction(X+1,X)
        for u,v in zip(pairs[::2],pairs[1::2]):
            assert 0<v<=u and Fraction(u,v)<=cover
            cover*=Fraction(u,v)
            U*=u;V*=v
        assert cover>=2 and cover==Fraction((X+1)*U,X*V)
        print('ratio',X,U,V)
    else:
        X,unused,a,b,flat=row
        assert 0<=a<b<=95 and 1<X<2**20 and len(flat)%2==0
        assert max(flat)<64 and min(flat)>0
        print('cyclic',X,a,b,len(flat)//2,*flat)
