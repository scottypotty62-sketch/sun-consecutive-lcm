"""Construct scalar schedules from the formulas and raw tables.

Only exact integers are used. The role of E is checked by taking an integer
power of a known quotient, avoiding decimal or rounded radicals.
"""
from math import isqrt,comb,prod,factorial,gcd,lcm
from dataclasses import dataclass
from functools import cached_property
from hashlib import sha256
from collections import Counter
import itertools,sys, argparse,time
from input import check
from certificates import read_finite

def cd(x,y):
    return (x+y-1)//y

def sieve(n):
    # A deliberately simple primality test for small arguments.
    return [x for x in range(2,n+1) if all(x%d for d in range(2,isqrt(x)+1))]

PRIMES=sieve(4095)
def powers(p,N):
    q=p
    while q<=N:
        yield q
        q*=p
PP=sorted((q,p) for p in PRIMES for q in powers(p,4095))
LC=[1]
for h in range(1,4096):
    LC.append(lcm(h,LC[-1]))
W31=LC[31]

class Metadata:
    def __init__(self,k):
        check(50<=k<=4095,'length')
        self.k=k
        K=k-1
        H=k//2
        M=factorial(K)
        pi=sum(p<k for p in PRIMES)
        W=LC[K]
        G=gcd(M,k*M//LC[H])
        # Check the closed form of G against the level-by-level product.
        check(G==prod(pow(p,max(1,k//q-1)) for q,p in PP if q<k),('G',k))
        check(G%W==0 and M%G==0 and G%factorial(K//2)==0,('common',k))
        t=K.bit_length()
        B=1<<k.bit_length()
        h=H-1-B//32
        # The integral positions nearest the ends under Section 6.
        check(0<h and 2*h<=k-2-B//16,('position',k))
        C=max(factorial(h)*factorial(K-h),M//(M&-M))
        L=(39*k)//100
        s=max(3,k//18)
        g=3 if k==53 else 2
        m=4
        J=(k-pi-2*s-2*m+1-g)//2
        check(1<=s<=L-pi and m<=H-pi-2*s,('slot count',k))
        check(J>=1 and 2*J+g-1<=k-pi-2*s-2*m,('pair count',k))
        P=1
        beta=[]
        for j in range(4):
            check(G%(P*W)==0,('radix start',k,j))
            q=G//(P*W)
            z=next(d for d in range(H,0,-1) if q%d==0) if j<3 else k-1
            last=z if j==3 else 2*z-1
            check(z>=2 and last<k and W%LC[last]==0,('radix range',k,j))
            beta.append(z)
            P*=z
        T=P
        S0=cd(992*(k+3*T+C+pi*isqrt(M)),W31)*W31
        check(S0<=M,('slope',k))
        check(W31%16==0 and S0%W31==0,'dyadic scales')
        self.K,self.pi,self.M,self.G,self.t,self.T=K,pi,M,G,t,T
        self.B,self.h,self.C,self.beta,self.S0=B,h,C,tuple(beta),S0
        self.L,self.s,self.g,self.J=L,s,g,J
        self.N=(T-2)//(2*k)
        self.interior=factorial(H)*factorial(K-H)
        self.basic=factorial(L-1)*factorial(k-L)
        self.Q=pi
        self.last=s+J
        self.ftr=cd(4*k,g)
        check(self.N>=0 and self.interior<=self.basic,'caps')
    @cached_property
    def E(self):
        k,L=self.k,self.L
        return prod(pow(p,(L-1-(k%q))//q) for q,p in PP if q<k and 0<k%q<L)

    def exterior(self,need,j):
        if need<=self.basic:return True
        z=self.M//need
        if z<self.k:return False
        u=self.L-self.pi-j
        # The required ceiling of the u-th root is <= z iff E <= z**u.
        return (z.bit_length()-1)*u>=self.E.bit_length() or pow(z,u)>=self.E

    def step(self,j):
        if j<self.s:
            f=self.ftr if j==self.s-1 else 16
            return f,60*(f-1),32
        return 2,cd(16*self.k,self.g+2*(j-self.s)),16

def advance(A,f,X):
    if X&(X-1):return f*A//X
    b=X.bit_length()-1
    if f==2:return A>>(b-1)
    if f==16:return A>>(b-4)
    return (A*f)>>b

def greedy(m,tests,d):
    j=0; A=m.S0//d; path=[]
    while A>m.N:
        if j>=m.last:raise RuntimeError(('out of steps',m.k,d,A.bit_length(),j))
        f,minX,weight=m.step(j)
        for X,U,V,Q,ix in tests:
            if X<minX:raise RuntimeError(("no eligible precision",m.k,d,j,m.s,m.J))
            if A<weight*V or A*(f-1)<2*X: continue
            if j<m.s:
                if not m.exterior(A*U,j):continue
            elif A.bit_length()+U.bit_length()>=m.interior.bit_length() and A*U>m.interior:
                continue
            path.append(ix)
            A=advance(A,f,X)
            j+=1
            break
        else:
            raise RuntimeError(('no legal precision',m.k,d,A.bit_length(),j,m.s,m.J))
        if len(path)!=j:
            raise RuntimeError(('stopped at precision cutoff',m.k,d,A.bit_length(),j,m.s,m.J))
    return path,A

def run(start,stop,check_nets=True,output=None):
    tests=read_finite(check_nets)
    from time import perf_counter as timer
    begin=timer()
    counts=Counter()
    ok=set()
    tprev=-1;Gprev=1
    longest=(0,0,0)
    paths=0; digest=sha256(); runs=0
    for k in range(start,stop+1):
        m=Metadata(k)
        check(m.G%Gprev==0,'G monotonicity')
        Gprev=m.G
        if tprev!=m.t:
            ok.clear()
            tprev=m.t
        # Divisibility continues at larger lengths within a dyadic block.
        checked=set()
        for _,_,_,Q,ix in tests:
            if abs(ix) not in ok and abs(ix) not in checked:
                if (m.G%(Q<<m.t))==0: ok.add(abs(ix))
                checked.add(abs(ix))
        valid=[row for row in tests if abs(row[-1]) in ok]
        for d in [1,2,4,8,16]:
            path,A=greedy(m,valid,d)
            check(1<=A<=m.N,('terminal cap',k,d))
            longest=max(longest,(len(path),k,d))
            counts.update(path)
            paths+=1
            comp=[(i,len(list(xs))) for i,xs in itertools.groupby(path)]
            runs+=len(comp)
            line=' '.join(map(str,[k,d,A]+[str(i)+':'+str(n)for i,n in comp]))+'\n'
            digest.update(line.encode())
            if output: output.write(line)
        if k in [start,stop,50,53,64,128,256,512,1024,2048] or k%500==0:
            print('k',k,'legal tests',len(valid),'longest',longest,'seconds',round(timer()-begin,2),flush=True)
    print('Totals',start,stop,'paths',paths,'pair steps',sum(counts.values()),'longest',longest,
          'runs',runs,'test indices used',len(counts))
    print('Index frequencies',counts.most_common())
    print('Path summary SHA-256',digest.hexdigest())

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--start',type=int,default=50)
    p.add_argument('--stop',type=int,default=4095)
    p.add_argument('--paths',type=argparse.FileType('w'))
    p.add_argument('--skip-buckets',action='store_true',help='Diagnostics only. No coverage claim without checking the table.')
    a=p.parse_args()
    if a.skip_buckets: print('Diagnostic run. Cyclic net tests skipped.')
    run(a.start,a.stop,not a.skip_buckets,a.paths)
