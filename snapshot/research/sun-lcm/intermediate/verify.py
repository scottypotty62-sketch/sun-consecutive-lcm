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
LOW, HIGH, MOVE = 256, 2658, 4
FIRST, LAST = 33, 49
SUPPORT = 32
# Parameters s, g, w, 1000*beta, d, 100*eta. See proof for the formulas.
SPECIAL = {
    33:(2,1,10,140,16,15),
    34:(2,2,8,155,16,15),
    35:(3,1,8,135,8,16),
    36:(3,2,8,135,8,16),
    41:(3,2,9,135,8,24),
    47:(3,1,8,135,8,30),
}
DEFAULT = (3,1,7,95,5,25)
SITE = {33,34,37}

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
    if k in SITE:
        return lcm(g,M//comb(k-1,i))
    return g

def profile_row(k,D):
    r=1
    f=D//(D&-D)
    while (f//r).bit_length()>125:
        r*=3
    assert D%r==0
    y=D//r
    seq=[D]
    for p in primes(k):
        e=0
        while y%p==0:
            e+=1
            y//=p
        if p==2:seq.append(e)
        elif e:seq.extend((p,e))
    assert y==1
    return r,' '.join(map(str,seq))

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
    lines=execute(exe,[s for _,s in data.values()])
    assert len(lines)==len(data)
    raw={}
    for D,row in zip(data,lines):
        dd,*x=map(int,row.split())
        r=data[D][0]
        assert D==dd and len(x)==(D//r).bit_length()
        assert min(x)>=1
        raw[D]=x
    print('Verified',len(raw),'divisor profiles',flush=True)
    return raw

def fill(k,raw):
    out=[]
    for i in range(k//2+1):
        D=base(k,i)
        x=raw[D]
        r=profile_row(k,D)[0]
        if r==1:
            out.append((D,x))
            continue
        # May first rescale z by r. On a binary octave at exponent j,
        # z/r lies in octave j-b or j-b+1, where b=bit_length(r).
        b=r.bit_length()
        w=[]
        for j in range(D.bit_length()):
            v=x[j] if j+1<len(x) else 0
            if j>=b:
                assert j-b<len(x)
                v=max(v,min(x[j-b:j-b+2]))
            assert v>=1
            w.append(v)
        out.append((D,w))
    return out

def initialize(k,w,beta):
    K=k-1
    M=factorial(K)
    pi=len(primes(k))
    B=1
    while B<=F(k,2)+F(B,w+1):B*=2
    t=F(1,2)+F(B,w+1)
    h=ceil(F(K,2)-t)
    assert 0<=h<=K//2 and t+F(K,2)<B
    C2=M//comb(K,h)
    Codd=M//(M&-M)
    E=pi*isqrt(M)+k+2*HIGH
    C=max(C2,Codd)+E
    Z=max(t*C2,F(K*Codd,2))+F(K*E,2)
    assert beta*K>F(1,2)
    Smin=(Z+beta*K*C)/(beta*K-F(1,2))
    period=lcm(*range(1,w+1))
    S0=period*ceil(w*Smin/period)
    assert S0<=M
    return B,C,Z,S0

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

def check_one(k,pars,raw):
    s,g,w,bn,d,en=pars
    eta=F(en,100)
    beta=F(bn,1000)
    assert 0<eta<F(1,2) and s>=1 and d>=1 and g>=1
    pi=len(primes(k))
    K=k-1
    H=k//2
    assert H-pi-s>=2
    sep=2*(H-pi-s-1)
    tail=(HIGH-LOW-2)*sep//K
    J=(k-pi-2*s-4-g+1)//2
    assert J>=1
    B,C,Z,S0=initialize(k,w,beta)
    site=fill(k,raw)
    everywhere=band(site)
    maxlast=0
    plans=[]
    for u in range(1,w+1):
        assert S0%u==0
        A=S0//u
        assert A>C
        lam=F(A-C,A)
        Q=F(1,2)-(F(A,2)+Z)/(K*(A-C))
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
        maxlast=max(maxlast,A)
        assert A<=tail,(k,u,A,tail)
        plans.append(path)
    print('k',k,'denominators',w,'longest plan',max(map(len,plans)),'max terminal cap',maxlast,'allowed',tail,flush=True)
    return plans

def verify_all(raw):
    out={}
    for k in range(FIRST,LAST+1):
        out[k]=check_one(k,SPECIAL.get(k,DEFAULT),raw)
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
