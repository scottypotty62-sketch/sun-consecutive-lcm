"""Independent arithmetic replay for the seven-row finite schedules."""
from math import prod,factorial,gcd,isqrt,lcm
from collections import Counter
from pathlib import Path
import json
import os,sys,gzip
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
os.environ['SUN_LCM'] = str(HERE)
from input import raw
rows=raw('nets.json')
plans=json.loads(gzip.decompress((HERE/'smallplans.json.gz').read_bytes()))
use=Counter()
def val(n,p):
    i=0
    while n%p==0:n//=p;i+=1
    return i
def prime(p):
    return p>1 and all(p%d for d in range(2,p))
def verify(k,report):
    s,g,bs=report['s'],report['g'],report['radices']
    S0,caps=report['star'],report['caps']
    hi=k//2;M=factorial(k-1)
    ps=[i for i in range(2,k) if prime(i)]
    t=k.bit_length();h=hi-1-(1<<t)//32
    owner=max(factorial(h)*factorial(k-1-h),M>>val(M,2))
    G=gcd(M,factorial(k)//lcm(*range(1,hi+1)))
    m=4;T=prod(bs)
    assert S0>0 and S0<=M and S0%lcm(*range(1,32))==0
    assert 992*(k+3*T+owner+len(ps)*isqrt(M))<=S0
    P=1
    for j,b in enumerate(bs):
        assert 2<=b<k
        assert all(G%(i*P)==0 for i in range(1,(2*b if j<3 else b+1)))
        P*=b
    assert P==T and m==len(bs) and m+len(ps)+2*s<=hi
    L=39*k//100
    assert 1<=s and s+len(ps)<=L
    E=prod(p**val(factorial((L-1)//(p**val(k,p))),p) for p in ps)
    for j,D in enumerate(caps[:-1]):
        b=M//D
        assert D<=factorial(L-1)*factorial(k-L) or (b>=k and b**(L-len(ps)-j)>=E)
    assert len(caps)==s+1 and caps[-1]<=factorial(hi)*factorial(k-1-hi)
    J=(k-len(ps)-2*s-2*m-g+1)//2
    assert J>=1 and g>=1 and 2*J+g-1<=k-len(ps)-2*s-2*m
    assert len(report['paths'])==5
    for path,d in zip(report['paths'],[1,2,4,8,16]):
        A=S0//d
        for i,(row,f) in enumerate(path):
            use[row]+=1
            X,_,a,b,pairs=rows[abs(row)-1]
            F=prod(p**e for p,e in zip(pairs[::2],pairs[1::2]))
            D0=F<<(b-a)
            U,V=(F+(1<<(a+1))-1)>>(a+1),1<<b
            assert D0<=2*U*V and G%(D0<<t)==0
            if row<0:U,V=V,2*U
            assert 2*X<=(f-1)*A and A*U<=caps[min(i,s)]
            if i<s:
                assert 32*V<=A and 60*(f-1)<=X and (f>=10 if i+1<s else f*g>=4*k)
            else:
                assert A>=16*V and 16*k<=X*(g+2*(i-s))
            assert f>=2 and i<s+J
            A=f*A//X
        assert 2*k*A+2<=T
assert __debug__
assert sorted(map(int,plans))==list(range(50,301))
for k in range(50,301):verify(k,plans[str(k)])
print('Verified',len(plans),'lengths and',sum(use.values()),'steps, assuming cyclic cover statements.')
print('Signed rows',sorted(use.items()))
