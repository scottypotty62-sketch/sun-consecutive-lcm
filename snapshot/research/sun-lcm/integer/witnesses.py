"""Construct explicit witnesses independently of the profile enumerator.
Optional, run python3 witnesses.py after verify.py.
"""
from verify import *
from bisect import bisect_right
from random import Random
from math import gcd

def valuation(n,p):
    e=0
    while n%p==0:n//=p;e+=1
    return e

@lru_cache(800)
def divisor_halves(k,D):
    left=[1]
    right=[1]
    for p in primes(k):
        e=valuation(D,p)
        D//=p**e
        powers=[p**j for j in range(1,e+1)]
        a=left if len(left)<len(right) else right
        a.extend([x*y for x in a for y in powers])
    assert D==1
    return sorted(left),sorted(right)

def down(k,D,z):
    u=floor(z)
    x,y=divisor_halves(k,D)
    best=0
    for a in x:
        if a>u:break
        b=y[bisect_right(y,u//a)-1]
        best=max(best,a*b)
        if best==u:break
    assert best>=1 and best<=z and D%best==0
    return best

def quad_values(total,d,y):
    GP=common(SUPPORT)
    b=(2*(y-total//2)+d)//(2*d)
    a=total-b
    assert min(a,b)>=LOW and max(a,b)<=HIGH
    for t in sorted(range(-MOVE,MOVE+1),key=abs):
        v=b-t
        u=a+t
        target=y-d*v
        for j in range(max(1,target-v+1),min(u,target)):
            c=j;w=target-j
            out=[u-c,c,v-w,w]
            if all(r>0 and GP%r==0 for r in out):return out
    raise RuntimeError('Missing terminal representation')

def block(n,k,r,j0=None):
    x=list(range(r,r+k))
    W=prod(x)
    D=[gcd(W//t,factorial(k-1)) for t in x]
    c=[1]*k
    free=set(range(k))
    for p in primes(k):
        i=max(range(k),key=lambda j:(valuation(x[j],p),-abs(2*j-(k-1)) if j0 is None else int(j!=j0)))
        free.discard(i)
        c[i]*=p**valuation(D[i],p)
    return x,W,D,c,free

def witness(n,k,plans,forced=None,*,return_terms=False):
    paths,masks=plans
    M=factorial(k-1)
    K=k-1;H=k//2
    S0,pars=PLANS[k]
    assert n>=factorial(k)
    r=floor(F(n,S0)-F(K,2)+F(1,2))
    x,W,D,c,free=block(n,k,r)
    powers,prices=coefficient_table(k)
    i=max(set(range(k))-free,key=c.__getitem__) if forced is None else forced
    mask=ref_case(k,x[i])
    dm,j0=masks.get((i,mask),(1,i))
    assert x[i]%dm==0
    S=S0*dm
    r=x[i]//dm-j0
    assert r>0
    if dm!=1:x,W,D,c,free=block(n,k,r,j0)
    plan=paths[dm]
    saving,s,g,dd,en=pars[dm]
    pi=len(primes(k))-saving
    assert len(free)>=k-pi
    assert all(D[i]%base(k,i)==0 for i in free)
    assert all(D[i]%c[i]==0 for i in range(k))
    free=sorted(free)
    steps=list(zip(free[:s],free[-s:][::-1]))
    a=free[s-1]+1
    z=free[-s]
    free=free[s:-s]
    adj=[j for j in range(a,z-1,2) if j in free and j+1 in free]
    p=adj[0];q=adj[-1];d=q-p
    sep=2*(H-pi-s-1)
    assert d>=sep
    for j in (p,p+1,q,q+1):
        free.remove(j)
        c[j]=0
    J=(k-pi-2*s-4-g+1)//2
    steps.extend(zip(free[:J][::-1],free[-J:]))
    tail=(HIGH-LOW-2)*sep//K
    b0=LOW+1+ceil(F((2*p+1)*tail,2*d))
    a0=LOW+1+ceil(F((2*K-2*q-1)*tail,2*d))
    assert LOW<=min(a0,b0)<=max(a0,b0)<=HIGH
    mass=sum(c)+a0+b0
    mom=sum(i*v for i,v in enumerate(c))+p*(a0+b0)+d*b0+(a0+b0)//2

    R=S-mass
    B=n-r*S-mom
    for j,(A,lam,Q,delta,qeta,E,alpha,beta) in enumerate(plan):
        assert lam*A<=R<=A and 0<=B<=K*R
        i,h=steps[j]
        assert c[i]==c[h]==1
        if j==0:assert Q*K*R<=B<=(1-Q)*K*R
        else:assert (i+Q*(h-i))*R<=B<=(h-Q*(h-i))*R
        rho=delta*E
        def increments(center):
            u=(h*R-B-(h-center)*rho)/(h-i)
            return u,R-rho-u
        if delta:
            si,sh=steps[j+1]
            L=si+qeta*(sh-si)
            U=sh-qeta*(sh-si)
            def residual(center):
                u0,u1=increments(center)
                assert min(u0,u1)>=0
                return rho*(center-L)-sum(max(L-i0,0)*(alpha*(1+y0)+beta) for i0,y0 in [(i,u0),(h,u1)])
            f0=residual(L);f1=residual(U)
            assert f0<=0<=f1
            center=L if f0==f1 else L+(U-L)*(-f0)/(f1-f0)
            assert residual(center)==0
        else:
            center=F(i+h,2)
            L=0;U=K
        ui,uh=increments(center)
        for v,y in [(i,ui),(h,uh)]:
            assert y>=0 and D[v]>=1+y
            c[v]=down(k,base(k,v),1+y)
            assert 0<=1+y-c[v]<=alpha*(1+y)+beta
            R-=c[v]-1
            B-=v*(c[v]-1)
        assert rho<=R<=rho+E and L*R<=B<=U*R
    assert 0<=R<=tail
    T=a0+b0+R
    Y=d*b0+(a0+b0)//2+B-p*R
    c[p],c[p+1],c[q],c[q+1]=quad_values(T,d,Y)
    terms=[a*b for a,b in zip(c,x)]
    assert all(m>0 and D[i]%m==0 for i,m in enumerate(c))
    assert sum(c)==S and sum(terms)==n and lcm(*terms)==W
    if return_terms:return r,tuple(terms)
    return dm,W.bit_length()

def test_all(plans):
    rng=Random(272625)
    total=0
    for k,(paths,masks) in plans.items():
        S,pars=PLANS[k];K=k-1;N=factorial(k)
        powers,costs=coefficient_table(k)
        p=primes(k)
        seen=set()
        for (i,mask),(dm,j0) in masks.items():
            if dm in seen:continue
            y=prod(z*q**(st-1) for z,q,st in zip(powers,p,mask) if st)
            y*=1+prod(p)*N
            n=S*(y-i)+S*K//2
            got,bits=witness(n,k,plans[k],i)
            assert got==dm
            total+=1;seen.add(got)
        for n in [N,N+1,2**173*N+1]+[N+rng.randrange(N*N) for _ in range(15)]:
            got,bits=witness(n,k,plans[k])
            seen.add(got)
            total+=1
        assert seen==set(paths)
        print('Direct checks through k',k,'cumulative',total,'scales covered',sorted(seen),flush=True)
    print('PASS',total,'witnesses')

if __name__=='__main__':
    with TemporaryDirectory() as temp:
        exe=Path(temp)/'profiles'
        compile_local(exe,'profiles')
        test_all(verify_all(read_rows(exe)))
