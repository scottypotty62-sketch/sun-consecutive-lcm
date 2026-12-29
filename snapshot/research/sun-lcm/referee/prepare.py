from math import factorial,lcm,gcd,prod,isqrt
from functools import lru_cache
from pathlib import Path
@lru_cache(None)
def primes(k):
    return tuple(p for p in range(2,k) if all(p%a for a in range(2,isqrt(p)+1)))
@lru_cache(None)
def factors(k):
    return tuple((p,p**a) for p in primes(k) for a in range(1,k.bit_length()) if p**a<k)
@lru_cache(None)
def common(k):
    d=prod(p**max(1,k//q-1) for p,q in factors(k))
    m=lcm(*range(1,k//2+1))
    assert d*(m//gcd(k,m)) == factorial(k-1)
    return d
@lru_cache(None)
def weights(k):
    return tuple(factorial(i)*factorial(k-1-i) for i in range(k))
@lru_cache(None)
def caps(k):
    return tuple(lcm(common(k),a) if k<=34 or k==37 else common(k) for a in weights(k))
def getrows():
    data={}
    for line in Path("logs/octaves.dat").read_text().splitlines():
        D,r,*values=map(int,line.split())
        assert D%r==0 and (D//r).bit_length()==len(values)
        assert min(values)>=1 and max(values)<=2**50
        data[D]=values
    return data
if __name__=='__main__':
    for d in sorted(set(x for k in range(23,50) for x in caps(k))):
        print(d)
