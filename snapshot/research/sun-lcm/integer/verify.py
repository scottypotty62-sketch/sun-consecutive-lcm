"""Exact certificate for the finite interval. No search data or nonstandard Python modules.

Run python3 verify.py. A C++17 compiler is needed for the two finite enumerations.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import ceil, comb, factorial, floor, gcd, isqrt, lcm, prod
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import subprocess

if not __debug__:
    raise SystemExit("Please run with assertions enabled.")
HERE = Path(__file__).resolve().parent
from plans import PLANS

LOW, HIGH, MOVE = 128, 1660, 6
FIRST, LAST = 23, 32
SUPPORT = 23

LAMBDA, TARGET = F(61,100), F(83,200)

@lru_cache(None)
def primes(k):
    return [p for p in range(2,k) if all(p%j for j in range(2,isqrt(p)+1))]

@lru_cache(None)
def common(k):
    M=factorial(k-1)
    h=lcm(*range(1,k//2+1))
    d=h//gcd(h,k)
    assert M%d==0
    return M//d

@lru_cache(None)
def base(k,i):
    M=factorial(k-1)
    g=common(k)
    return lcm(g,M//comb(k-1,i))

def profile_row(k,D):
    y=D
    seq=[D]
    for p in primes(k):
        e=0
        while y%p==0:
            e+=1
            y//=p
        if p==2:seq.append(e)
        elif e:seq.extend((p,e))
    assert y==1
    return ' '.join(map(str,seq))

def execute(exe,lines):
    text='\n'.join(lines)+'\n'
    out=subprocess.run([str(exe)],input=text,text=True,check=True,stdout=subprocess.PIPE).stdout
    return out.splitlines()

def compile_local(target,program):
    subprocess.run(['g++','-O3','-std=c++17',str(HERE/(program+'.cpp')),'-o',str(target)],check=True)

def check_correction(exe):
    row=' '.join(map(str,(SUPPORT,LOW,HIGH,2,LAST-2,MOVE)))
    lines=execute(exe,[row])
    assert len(lines)==1 and lines[0].startswith(row+' PASS ')
    for k in range(FIRST,LAST+1):
        assert common(k)%common(SUPPORT)==0
    print('Correction table',lines[0],flush=True)

def read_rows(exe):
    data={}
    for k in range(FIRST,LAST+1):
        for i in range(k//2+1):
            D=base(k,i)
            data[D]=profile_row(k,D)
    lines=execute(exe,list(data.values()))
    assert len(lines)==len(data)
    raw={}
    for D,row in zip(data,lines):
        dd,*x=map(int,row.split())
        assert D==dd and len(x)==D.bit_length()
        assert min(x)>=1
        raw[D]=x
    print('Verified',len(raw),'divisor profiles',flush=True)
    return raw

def fill(k,raw):
    out=[]
    for i in range(k//2+1):
        D=base(k,i)
        out.append((D,raw[D]))
    return out

def band(rows):
    return min(D for D,x in rows),list(map(min,zip(*(x for D,x in rows))))

def affine_bound(A,rows,W,delta):
    # Construct an affine majorant a*z+b for the downward shortfall.
    # Increasing E enlarges the tested domains. The successful final
    # iteration checks the required inequalities from scratch.
    E=F(0)
    for _ in range(25):
        rho=delta*E
        maxima={}
        for (D,profile),lo,hi in rows:
            lo-=W*rho
            assert 1<=lo<=hi<=D
            for j in range(floor(lo).bit_length()-1,floor(hi).bit_length()):
                v=profile[j]
                upper=min(hi,1<<(j+1))
                maxima[v]=max(maxima.get(v,0),upper)
        options=sorted(maxima,key=maxima.get,reverse=True)[:6]+[min(maxima),0]
        choices=[]
        for x in options:
            a=F(1,x+1) if x else F(0)
            b=max([F(0)]+[(F(1,v+1)-a)*u for v,u in maxima.items() if v<x or not x])
            choices.append(((a*(A+2)+2*b)/(1+a*delta),a,b))
        estimate,a,b=min(choices)
        if estimate<=E:
            assert a>=0 and b>=0 and a*(A+2-rho)+2*b<=E
            assert all((F(1,v+1)-a)*u<=b for v,u in maxima.items())
            assert E>0
            return E,a,b
        E=estimate
    raise ValueError("No admissible affine bound")

def descent(k,pi,S,s,g,d,en,raw,lam=LAMBDA,Q=TARGET):
    K=k-1
    H=k//2
    eta=F(en,100)
    assert 0<eta<F(1,2) and s>=1 and d>=1 and g>=1
    assert H-pi-s>=2 and S<=factorial(K)
    sep=2*(H-pi-s-1)
    tail=(HIGH-LOW-2)*sep//K
    J=(k-pi-2*s-4-g+1)//2
    assert J>=1
    site=fill(k,raw)
    everywhere=band(site)
    A=S
    assert Q*K>pi
    path=[]
    for r in range(s+J):
        if r<s:
            W=F(1)
            if r==0:
                def f(i):return (Q*K-i)/(K-i)
                rows=[(site[min(i,K-i)],1+A*lam*f(pi-i),1+A*(1-f(i))) for i in range(pi+1)]
            else:
                rows=[(site[min(i,K-i)],1+A*lam*Q,1+A*(1-Q)) for i in range(r,r+pi+1)]
        else:
            W=F(K-2*s,g+2*(r-s))
            rows=[(everywhere,1+A*lam*Q,1+A)]
        if r+1<s:
            width=K-pi-2*(r+1)
            assert width>=1
            q=eta
            delta=(q+F(1+pi,width))/(1-2*q)
        elif r+1==s:
            q=F(1,2+d)
            delta=(F(K-2*r,g)-1+q)/(1-2*q)
        else:
            q=F(1,2+d)
            delta=F(1,d) if r+1<s+J else F(0)
        assert delta>=0
        E,a,b=affine_bound(A,rows,W,delta)
        rho=delta*E
        assert rho<=A*lam
        path.append((A,lam,Q,delta,q,E,a,b))
        A=floor((1+delta)*E)
        if A<=tail:break
        if delta==0:break
        Q=q
        lam=delta/(1+delta)
    assert A<=tail,(k,S,pi,A,tail)
    return path

def power(k,p):
    a=p
    while a*p<=k:a*=p
    return a

@lru_cache(None)
def coefficient_table(k):
    K=k-1
    ps=primes(k)
    powers=[power(k,p) for p in ps]
    costs=[]
    for i in range(k):
        n=factorial(i)*factorial(K-i)
        row=[1]
        for p in ps:
            m=1
            while n%p==0:n//=p;m*=p
            row+= [y*m for y in row]
        assert n==1
        costs.append(row)
    return powers,costs

def residue_bounds(k):
    K=k-1
    M=factorial(K)
    return isqrt(M)+len(primes(k))*(1<<((M.bit_length()+2)//3))+k+2*HIGH

def check_price(k,S,E,i,c,lam,Q):
    # Initial centering error at most one half.
    K=k-1
    rem=S-E-c
    if rem*lam.denominator<lam.numerator*S:return False
    radius=F(1,2)-Q
    z=(abs(2*i-K)*c+K*E+S)
    numer=2*K*radius.numerator*rem-radius.denominator*z
    return numer>=0

def initial_bounds(k,dm):
    if k==25:return F(4,5),F(43,100)
    return (F(43,100) if (k,dm)==(26,77) else LAMBDA),TARGET

def valuation(n,p):
    r=0
    while n%p==0:
        n//=p
        r+=1
    return r

def layers(k,j):
    # Value 0 means below the maximum prime power. Positive states
    # below this cap are single valuations. The last state is unbounded.
    return 6 if (k,j)==(23,0) else 2 if (k<=25 and j<5) else 1

def ref_case(k,y):
    powers,_=coefficient_table(k)
    return tuple(0 if y%q else min(layers(k,j),1+valuation(y//q,p))
                 for j,(p,q) in enumerate(zip(primes(k),powers)))

def refined_options(k,state,dm):
    ps=primes(k)
    P,_=coefficient_table(k)
    # Intervals for v_p(y), truncated above at infinity (None).
    fields=[]
    total=1
    for j,(p,q,u) in enumerate(zip(ps,P,state)):
        a=valuation(q,p)
        low=(a+u-1 if u else 0)
        high=a-1 if not u else (low if u<layers(k,j) else None)
        total*=p**low
        power_d=valuation(dm,p)
        if power_d>low:return None
        fields.append((p,a,low-power_d,None if high is None else high-power_d))
    if total%dm:return None
    return fields

def refined_allowed(k,state,dm,j0,fields):
    # Return the largest allowed integer numerator for an error e=numer/(2*dm).
    S,opts=PLANS[k]
    saving=opts[dm][0]
    ps=primes(k)
    P,rows=coefficient_table(k)
    K=k-1
    E=residue_bounds(k)
    T=S*dm
    lam,Q=initial_bounds(k,dm)
    radius=F(1,2)-Q
    far=max(j0,K-j0)
    possible=[0]*k
    forced=0
    for j,(p,a,lo,hi) in enumerate(fields):
        if lo>a or (lo==a and P[j]>far):
            possible[j0]|=1<<j
            forced+=1
            continue
        if hi is None or hi>a or (hi==a and P[j]>far):
            possible[j0]|=1<<j
        step=p**lo
        bad=(p**(hi+1) if hi is not None and hi<a else 0)
        for t in range(j0%step,k,step):
            if t!=j0 and (not bad or (t-j0)%bad):
                possible[t]|=1<<j
    if saving>max(0,forced-1):return -1
    limit=2*dm*K
    for i,ms in enumerate(possible):
        c=rows[i][ms]
        rem=T-c-E
        if rem*lam.denominator<lam.numerator*T:return -1
        limit=min(limit,dm*(2*radius.numerator*K*rem-
                  radius.denominator*(abs(2*i-K)*c+K*E))//(radius.denominator*T))
        if limit<1:return -1
    return limit

def refine_cases(k):
    from itertools import product
    S,opts=PLANS[k]
    K=k-1
    P,rows=coefficient_table(k)
    E=residue_bounds(k)
    out={}
    assert opts[1][0]==0
    lam,Q=initial_bounds(k,1)
    for state in product(*[range(1+layers(k,j)) for j in range(len(P))]):
        left=[]
        for i in range(k):
            # At the initial block, break prime ties toward the midpoint.
            mask=sum(1<<j for j,v in enumerate(state) if v and
                    not (v==1 and layers(k,j)>1 and abs(2*i-K)>P[j]))
            if not check_price(k,S,E,i,rows[i][mask],lam,Q):left.append(i)
        for dm in opts:
            if not left:break
            if dm==1:continue
            fields=refined_options(k,state,dm)
            if fields is None:continue
            limits={}
            for i in left[:]:
                centre=round(F(K,2)+F(2*i-K,2*dm))
                for j0 in (centre,centre+1,centre-1):
                    if not 0<=j0<=K:continue
                    ep=abs((2*j0-K)*dm+K-2*i)+1
                    if j0 not in limits:
                        limits[j0]=refined_allowed(k,state,dm,j0,fields)
                    if ep<=limits[j0]:
                        out[i,state]=(dm,j0)
                        left.remove(i)
                        break
        assert not left,('uncovered refined case',k,state,left)
    return out


def verify_all(raw):
    out={}
    for k in range(FIRST,LAST+1):
        S,coeffs=PLANS[k]
        paths={}
        for dm,(saving,*pars) in coeffs.items():
            assert 0<=saving<len(primes(k)) and 1<=dm
            paths[dm]=descent(k,len(primes(k))-saving,dm*S,*pars,raw,*initial_bounds(k,dm))
        assignments=refine_cases(k)
        print('k',k,'plans',len(paths),'largest depth',max(map(len,paths.values())),
              'rescaled cases',len(assignments),'out of',k*(prod(1+layers(k,j) for j in range(len(primes(k))))),flush=True)
        out[k]=(paths,assignments)
    print('PASS',FIRST,'through',LAST,'inclusive')
    return out

def main():
    with TemporaryDirectory() as temp:
        t=Path(temp)
        compile_local(t/'quad','quad')
        check_correction(t/'quad')
        compile_local(t/'profiles','profiles')
        verify_all(read_rows(t/'profiles'))

if __name__=='__main__':
    main()
