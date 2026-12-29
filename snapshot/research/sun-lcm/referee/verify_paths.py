"""Independent verification of public plan choices, generated affine lines and scale choices.
Upstream routines are certificate proposers only. All propositions below are rechecked.
The helper octave.cpp reconstructs the profiles from integer capacities.
"""
from fractions import Fraction as R
from math import floor,ceil,factorial,isqrt,prod,lcm,gcd
from functools import lru_cache
from itertools import product
from collections import Counter
from pathlib import Path
from importlib.util import module_from_spec, spec_from_file_location
import sys
from prepare import getrows,caps,weights,common,primes
if not __debug__:raise RuntimeError("Run without -O")
raw=getrows()
stats=Counter()
reductions={int(v[0]):int(v[1]) for v in [s.split() for s in Path("logs/octaves.dat").read_text().splitlines()]}
assert set(raw)==set(D for k in range(23,50) for D in caps(k))
def load(folder):
    sys.modules.pop('plans',None)
    sys.path.insert(0,folder)
    spec=spec_from_file_location('source_'+folder,Path(folder)/'verify.py')
    mod=module_from_spec(spec)
    spec.loader.exec_module(mod)
    sys.path.pop(0)
    return mod

@lru_cache(None)
def breaks(D):
    m=reductions[D]
    bits=(D//m).bit_length()
    cuts=set([1,D,D//m,m])
    for j in range(bits):
        cuts.add(1<<j)
        cuts.add((1<<j)*m)
    return sorted(cuts)

def affine(D,L,H,a,b):
    """Account exactly for the option to rescale. Costs at both endpoints of each subinterval."""
    assert 1<=L<=H<=D
    m=reductions[D]
    cuts=[L]+[z for z in breaks(D) if L<z<H]+[H]
    for l,h in zip(cuts,cuts[1:]):
        # Include octave at l for z in [l,h). Its relative error bound also holds at h,
        # since the old rounded divisor is still a divisor, and taking a larger one helps.
        offered=[]
        for scale in set((1,m)):
            if l>=scale and h<=scale*(D//m):
                exponent=(l//scale).bit_length()-1
                offered.append(raw[D][exponent])
        x=max(offered)
        assert h<=(x+1)*(a*h+b)
        stats['affine intervals']+=1

def initial(k,d=1):
    if k==25:return R(4,5),R(43,100)
    if (k,d)==(26,77):return R(43,100),R(83,200)
    return R(61,100),R(83,200)
def check_path(k,pi,A,params,path,lam,Q):
    """params=(s,g,d,100*eta). pi counts occupied sites allowed, with savings."""
    s,g,d,en=params
    K=k-1
    assert pi>=1 and min(s,g,d,en)>0 and en<50
    assert 0<lam<=1 and Q*K>pi and Q<R(1,2) and 1<A<=factorial(K)
    assert k//2-s-pi>=2
    sep=2*(k//2-s-pi-1)
    lo,hi=(128,1660) if k<=32 else (256,2658)
    target=(hi-lo-2)*sep//K
    nested=(k-pi-2*s-4-(g-1))//2
    assert nested>=1 and 1<=len(path)<=s+nested
    assert 2*nested+g-1<=k-pi-2*s-4
    sites=caps(k)
    assert sites==sites[::-1]
    assert common(k)%common(23 if k<=32 else 32)==0
    stats['paths']+=1
    for j,(ap,lamp,qp,delta,q,E,a,b) in enumerate(path):
        assert (A,lam,Q)==(ap,lamp,qp)
        assert q==(R(en,100) if j+1<s else R(1,2+d))
        assert min(a,b,delta)>=0 and E>0
        assert 0<Q<R(1,2) and 0<q<R(1,2)
        assert A>target and 0<lam<=1
        inset=delta*(1-2*q)
        if j+1<s:
            width=K-pi-2*(j+1)
            assert width>=1 and (inset-q)*width>=pi+1
        elif j+1==s:
            assert (1+inset-q)*g>=K-2*j
        elif j+1<s+nested:
            assert inset>=q
        else:
            assert delta==0
        rho=delta*E
        assert 0<=rho<=lam*A and a*(A-rho+2)+2*b<=E
        subdomains=set()
        if j==0:
            # Shares of an exterior site i vary with opposite site K-u, 0 <= u <= pi-i.
            # Evaluate all possible deficits without the paper's surrogate function f.
            for i in range(pi+1):
                shares=[(K-u-ratio*K)/(K-u-i) for u in range(pi-i+1) for ratio in (Q,1-Q)]
                assert 0<min(shares)<=max(shares)<1
                subdomains.add((sites[i],1+lam*A*min(shares)-rho,1+A*max(shares)))
        elif j<s:
            for i in range(j,j+pi+1):
                subdomains.add((sites[i],1+lam*A*Q-rho,1+A*(1-Q)))
        else:
            width=g+2*(j-s)
            for F in set(sites[s:k-s]):
                subdomains.add((F,1+lam*A*Q-rho*R(K-2*s,width),1+A))
        for F,l,h in subdomains: affine(F,l,h,a,b)
        stats['steps']+=1
        A=floor(rho+E)
        Q=q
        lam=delta/(delta+1)
        if j+1<len(path):assert lam*A<=rho and A>target
    assert 0<=A<=target
    return A,target

@lru_cache(None)
def val(p,x):
    assert x>0
    v=0
    while x%p==0:x//=p;v+=1
    return v
@lru_cache(None)
def maxv(k,p):
    return sum(p**e<=k for e in range(1,k+1))
@lru_cache(None)
def base_case(k,i,p):
    """Can a prime in an exact top layer go to the anchor if ties favor the midpoint?"""
    K=k-1
    q=p**maxv(k,p)
    return not any((h-i)%q==0 and abs(2*h-K)<abs(2*i-K) for h in range(k))

@lru_cache(None)
def places(k,p,j,l,h,tie):
    """If y' is at j and i!=j wins p then v_p(i-j)=v_p(y') exactly.
    Indeed t=v_p(i-j)<=a and the winning valuation is >=a. If v_p(y')<t,
    the valuation at i stays below t. If v_p(y')>t the anchor beats i.
    The supersets used here therefore require no exploration of residues of y'.
    """
    a=maxv(k,p)
    assert 0<=l<=h
    arr=[i for i in range(k) if i!=j and l<=val(p,abs(i-j))<=h]
    if h>a or h==a and (not tie or all((i-j)%p**a for i in range(k) if i!=j)):arr.append(j)
    assert arr
    return tuple(arr)
@lru_cache(None)
def power(k,i,p):
    return p**val(p,weights(k)[i])
@lru_cache(16000)
def bound_costs(k,j,box,tie):
    forced=0
    costs=[1]*k
    for p,(l,h) in zip(primes(k),box):
        where=places(k,p,j,l,h,tie)
        forced+=int(where==(j,))
        for site in where:costs[site]*=power(k,site,p)
    return max(0,forced-1),tuple(costs)

@lru_cache(None)
def base_mass(k):
    M=factorial(k-1)
    c=1
    while c**3<=M:c*=2
    assert c==1<<((M.bit_length()+2)//3)
    return isqrt(M)+len(primes(k))*c+k+2*1660

@lru_cache(100000)
def price(k,T,i,c,e,lam,Q):
    K=k-1;E=base_mass(k)
    rem=T-c-E
    if rem<lam*T:return False
    center=R(K,2)
    # Bounds on B - KR/2 at both signs of the initial error
    return e*T+c*abs(i-center)+center*E <= (center-K*Q)*rem

def scale(k,S,plans,i,box,new,d,s=1,tie=True):
    assert d>0 and s>0 and S%s==0 and 0<=new<k
    T=S//s*d
    K=k-1
    assert 1<=T<=factorial(K) and prod(p**l for p,(l,h) in zip(primes(k),box))*s%d==0
    lam,Q=initial(k,d)
    nu=plans[(d,s)][0]
    newbox=tuple((l+val(p,s)-val(p,d),h+val(p,s)-val(p,d)) for p,(l,h) in zip(primes(k),box))
    assert min(l for l,h in newbox)>=0
    gain,costs=bound_costs(k,new,newbox,tie)
    assert gain>=nu
    center=R(K,2)
    error=max(abs((center-i+u)*s/d+new-center) for u in (R(1,2),R(-1,2)))
    assert k-center-error>=1
    assert all(price(k,T,j,c,error,lam,Q) for j,c in enumerate(costs))
    stats['rescalings']+=1

def check_initial(k,S,i,box,midpoint):
    c=1
    for p,(l,h) in zip(primes(k),box):
        a=maxv(k,p)
        if h<a:continue
        if midpoint and h==a and not base_case(k,i,p):continue
        c*=power(k,i,p)
    assert price(k,S,i,c,R(1,2),*initial(k))
    stats['unscaled']+=1

def field(k,p):
    a=maxv(k,p)
    m=6 if k==23 and p==2 else 2 if k<=25 and p<=11 else 1
    # 100 denotes infinity. After all allowed changes it remains above a.
    out=[(0,a-1)]+[(z,z) for z in range(a,a+m-1)]+[(a+m-1,100)]
    assert out[0][0]==0 and all(u+1==v for (_,u),(v,_) in zip(out,out[1:]))
    return out

def check_fields(k,S,plans,wins):
    options=[field(k,p) for p in primes(k)]
    count=scaled=0
    for v in product(*(range(len(o)) for o in options)):
        box=tuple(o[u] for o,u in zip(options,v))
        mask=v
        for i in range(k):
            key=(i,mask)
            if key in wins:
                d,j=wins[key]
                scale(k,S,plans,i,box,j,d)
                scaled+=1
            else:check_initial(k,S,i,box,True)
            count+=1
    assert scaled==len(wins)
    return count,scaled

def check_integer(folder):
    source=load(folder)
    data=source.verify_all(raw)
    assert sorted(data)==list(range(23,33))
    for k in sorted(data):
        paths,wins=data[k]
        S,rows=source.PLANS[k]
        assert set(paths)==set(rows) and rows[1][0]==0
        plans={(d,1):row for d,row in rows.items()}
        for d,path in paths.items():
            nu,*pars=rows[d]
            assert 1<=d<2**80 and 0<=nu<len(primes(k))
            check_path(k,len(primes(k))-nu,S*d,pars,path,*initial(k,d))
        count,scaled=check_fields(k,S,plans,wins)
        print('independent',folder,k,'states x positions',count,'rescaled',scaled,'schedules',len(paths),'PASS',flush=True)

def check_intermediate():
    source=load('intermediate')
    data=source.verify_all(raw)
    assert sorted(data)==list(range(33,50))
    for k in sorted(data):
        s,g,w,bn,d,en=source.SPECIAL.get(k,source.DEFAULT)
        K=k-1;M=factorial(K);pi=len(primes(k))
        t0=next(1<<a for a in range(1,k) if (1<<a)*w*2>(w+1)*k)
        radius=R(1,2)+R(t0,w+1)
        assert radius<R(K,2) and t0>R(K,2)+radius
        price2=max(x for i,x in enumerate(weights(k)) if abs(2*i-K)<=2*radius)
        odd=M
        while odd%2==0:odd//=2
        other=pi*isqrt(M)+k+2*2658
        mass=max(price2,odd)+other
        Z=max(2*radius*price2,K*odd)+K*other # twice the moment bound
        Kbeta=R(bn*K,1000)
        W=lcm(*range(1,w+1))
        S=W*ceil(R(w,W)*(Z+2*Kbeta*mass)/(2*Kbeta-1))
        assert 1<=S<=M and len(data[k])==w
        slack=[]
        for q,path in enumerate(data[k],1):
            assert S%q==0
            A=S//q
            assert A>mass
            first=R(A-mass,A)
            Q=R(1,2)-R(A+Z,2*K*(A-mass))
            final,target=check_path(k,pi,A,(s,g,d,en),path,first,Q)
            slack.append(target-final)
        print('independent intermediate',k,'smallest terminal slack',min(slack),'schedules',w,'PASS',flush=True)

if __name__=='__main__':
    check_integer('integer')
    check_intermediate()
    print('PASS',dict(stats))
