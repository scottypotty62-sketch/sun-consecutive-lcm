"""A direct integer audit of every valuation-vector row for lengths 23..32.

The arithmetic cost tests avoid all floating point. Independently check the
allowed-site rules by reducing each prime's contribution modulo p^(a+1).
"""
from constants import *
from collections import Counter
from itertools import product
from functools import lru_cache
from time import monotonic

def allowed(k,p,H,a,l,h,j0,is_original):
    # One p at a time. Return a k-bit possible-site mask and whether j0 is
    # guaranteed to be that prime's sole maximizing index.
    K=k-1
    center=1<<j0
    if is_original:
        can=l>=a and not (l==h==a and abs(2*j0-K)>H)
        return center if can else 0, False
    if l>a or (l==a and H>max(j0,K-j0)):return center,True
    out=0
    if h is None or h>a or (h==a and H>max(j0,K-j0)):
        out=center
    for j in range(k):
        if j==j0:continue
        d=abs(j-j0)
        if d%p**l==0 and (h is None or h>=a or d%p**(h+1)!=0):
            out|=1<<j
    return out,False

def check_prime_rule(k,p,H,a,l,h,original):
    # Any actual y under consideration occurs among these residues, with
    # valuation truncated to a+1. If a site has a still higher valuation
    # then it is the unique maximizer since p^(a+1)>k.
    modulus=p*H
    assert modulus>k and H==p**a and H<=k
    vals=[a+1]+[valuation(v,p) for v in range(1,modulus)]
    for j0 in range(k):
        feasible,forced=allowed(k,p,H,a,l,h,j0,original)
        for ybar,b in enumerate(vals):
            if b<min(l,a+1) or (h is not None and b>h):continue
            jvals=[vals[(ybar+j-j0)%modulus] for j in range(k)]
            level=max(jvals)
            assert level>=a
            maxima=[j for j,v in enumerate(jvals) if v==level]
            if original:
                # Only the possible ownership at j0 is constrained.
                if j0 in maxima and abs(2*j0-k+1)==min(abs(2*j-k+1) for j in maxima):
                    assert feasible & (1<<j0)
            else:
                if forced: assert maxima==[j0]
                if len(maxima)>1 and j0 in maxima:maxima.remove(j0)
                for j in maxima:assert feasible & (1<<j)
    return k*sum(b>=min(l,a+1) and (h is None or b<=h) for b in vals)

def by_length(k,base,plans):
    K=k-1
    M=factorial(K)
    P=primes(k)
    assert 2**(M.bit_length()-1)<=M<2**M.bit_length()
    E=isqrt(M)+len(P)*(1<<((M.bit_length()+2)//3))+k+2*1660
    U=[parts(k,p) for p in P]
    price=maskcost(k)
    tested=0
    @lru_cache(maxsize=None)
    def prime_table(index,kind,r,initial):
        nonlocal tested
        p=P[index]
        H,a,intervals=U[index]
        lo,hi=intervals[kind]
        assert lo>=r
        h=None if hi is None else hi-r
        tested+=check_prime_rule(k,p,H,a,lo-r,h,initial)
        return tuple(allowed(k,p,H,a,lo-r,h,j0,initial) for j0 in range(k))

    def max_z(m,j,c):
        # Solve the two simultaneous inequalities (A) for the integer
        # numerator z=2*m*e. Return the largest z that passes both.
        lam,twice= rowpars(k,m)
        S=m*base
        floorR=S-c-E
        if 100*floorR<lam*S:return -1
        excess=(100-twice)*K*floorR-100*(abs(2*j-K)*c+K*E)
        return min(m*K-1, m*excess//(100*S))

    shifts={m:tuple(valuation(m,p) for p in P)for m in plans}
    assert all(prod(p**e for p,e in zip(P,es))==m for m,es in shifts.items())
    def new_limit(m,tests,j0):
        masks=[0]*k
        forced=0
        for idx,row in enumerate(tests):
            mask,yes=row[j0]
            forced+=int(yes)
            while mask:
                bit=mask&-mask
                masks[bit.bit_length()-1]|=1<<idx
                mask-=bit
        if max(0,forced-1)<plans[m][0]:return -1
        least=m*K-1
        for j,mask in enumerate(masks):
            least=min(least,max_z(m,j,price[j][mask]))
            if least<1:break
        return least

    def alt(i,row,lo,cache):
        for m,exps in shifts.items():
            if m==1 or any(x>y for x,y in zip(exps,lo)):continue
            # nearest and both neighbors, with halves rounded toward
            # the larger integer. This has no floating-point tie issue.
            near=(K*m+2*i-K+m)//(2*m)
            for j0 in [near,near-1,near+1]:
                if j0<0 or j0>K:continue
                z=1+abs(m*(2*j0-K)+K-2*i)
                if z>=m*K:continue
                key=(m,j0)
                if key not in cache:
                    tests=tuple(prime_table(idx,kind,exps[idx],False)for idx,kind in enumerate(row))
                    cache[key]=new_limit(m,tests,j0)
                if cache[key]>=z:return m,j0
        raise ValueError(("uncovered valuation row",k,i,row,lo))

    chosen=Counter()
    fallback=0
    for row in product(*(range(len(u[2])) for u in U)):
        masks=[0]*k
        lo=[]
        for j,kind in enumerate(row):
            lo.append(U[j][2][kind][0])
            for i,(mask,_) in enumerate(prime_table(j,kind,0,True)):
                if mask:masks[i]|=1<<j
        cache={}
        for i,mask in enumerate(masks):
            if max_z(1,i,price[i][mask])>=1:
                chosen[1]+=1
                continue
            fallback+=1
            m,j0=alt(i,row,lo,cache)
            chosen[m]+=1
    total=k*prod(len(u[2]) for u in U)
    assert total==sum(chosen.values()) and total==chosen[1]+fallback
    return total,fallback,tested,chosen

def run():
    tests=cases=secondary=0
    for k,(base,plans) in read_plans().items():
        start=monotonic()
        n,b,t,C=by_length(k,base,plans)
        cases+=n;secondary+=b;tests+=t
        print(k,"rows",n,"rescales",b,"prime checks",t,"scales",dict(sorted(C.items())),
            "elapsed",round(monotonic()-start,2),flush=True)
    print("Rows",cases,"rescales",secondary,"prime-rule residue cases",tests)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable Python assertions.')
    run()
