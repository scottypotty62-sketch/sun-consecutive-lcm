"""Read only the mathematical schedule inputs from the archive."""
from pathlib import Path
from math import factorial, comb, prod, gcd, isqrt
from enumerate import common, primes
from fractions import Fraction
import ast, json

HERE=Path(__file__).resolve().parent
def getbase():
    own=HERE/"inputs"
    if own.is_dir():
        return own
    src=HERE.parent/"snapshot"/"research"/"sun-lcm"
    if src.is_dir():
        return src
    raise RuntimeError("Put integer/plans.py and constructor/{intermediate,integer}.json under inputs/")

def read_plans():
    data=(getbase()/"integer"/"plans.py").read_text()
    plans=ast.literal_eval(data[data.index('{'):])
    assert set(plans)==set(range(23,33))
    for k,(base,options) in plans.items():
        assert base>0 and 1 in options and options[1][0]==0
        for m,(nu,s,g,d,pct) in options.items():
            assert all(type(x)==int for x in (base,m,nu,s,g,d,pct))
            assert m>0 and m*base<=factorial(k-1)
            assert nu>=0 and s>=1 and g>=1 and d>0 and 0<pct<50
    return plans
def valuation(x,p):
    assert x>0
    c=0
    while x%p==0:
        c+=1
        x//=p
    return c
def parts(k,p):
    h=p
    while h*p<=k:
        h*=p
    t=(6 if k==23 and p==2 else (2 if k<=25 and p<=11 else 1))
    a=valuation(h,p)
    return h,a,[(0,a-1)]+[(a+v,a+v) for v in range(t-1)]+[(a+t-1,None)]
def rowpars(k,m):
    # (100 lambda, 200 Q)
    if k==25:return 80,86
    elif (k,m)==(26,77):return 43,83
    else:return 61,83
def maskcost(k):
    ps=primes(k)
    out=[]
    for i in range(k):
        cap=factorial(i)*factorial(k-1-i)
        costs=[1]
        for p in ps:
            power=p**valuation(cap,p)
            costs.extend([c*power for c in costs])
        assert costs[-1]==cap and len(costs)==1<<len(ps)
        out.append(costs)
    return out
