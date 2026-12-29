"""Additional direct diagnostic. Construct exact large witnesses without loading upstream code.
Supply the path to the companion block.cpp executable, then one or more integer lengths k>=50.
The only shared numerical inputs are the net choices and dyadic ladder certificates.
"""
from fractions import Fraction as R
from math import gcd,lcm,isqrt,prod,comb,factorial
from functools import lru_cache
from bisect import bisect_right
from pathlib import Path
from subprocess import Popen,PIPE
import json
import sys
if not __debug__:raise RuntimeError('Assertions required')
DATA=json.loads((Path(__file__).resolve().parents[1]/'tail/nets.json').read_text())
def valuation(z,p):
    assert z>0
    a=0
    while z%p==0:
        z//=p;a+=1
    return a
def prime(p):return all(p%d for d in range(2,isqrt(p)+1))

@lru_cache(None)
def halves(row):
    # Split the odd products, preparing two lists with comparable lengths.
    x,e,a,b,fac=DATA[row]
    groups=[[1],[1]]
    for p,v in zip(fac[::2],fac[1::2]):
        i=int(len(groups[0])>len(groups[1]))
        groups[i]=[y*p**j for j in range(v+1) for y in groups[i]]
    return sorted(groups[0]),sorted(groups[1])

def cyclic(row,z):
    X,unused,a,b,factors=DATA[row]
    A,B=halves(row)
    # Search the exact interval by matching two divisor products at successive shifts.
    # The cyclic proof guarantees one such match, including the wraparound octave.
    exponent=int(z).bit_length()-1
    lower=(X*z.numerator+(X+1)*z.denominator-1)//((X+1)*z.denominator)
    upper=int(z)
    for h in range(exponent-b,exponent-a+1):
        assert h>=0
        lo=max(1<<a,1+((lower-1)>>h))
        hi=min((1<<b)-1,upper>>h)
        if lo>hi:continue
        start=bisect_right(A,(lo-1)//B[-1])
        for i in range(start,len(A)):
            l=A[i]
            if l>hi:break
            j=bisect_right(B,hi//l)-1
            if j>=0 and l*B[j]>=lo:return (l*B[j])<<h
    raise AssertionError(('no actual cyclic divisor',row))

class Net:
    def __init__(self,ctx,X,U,V,need,key,ratios=()):
        self.ctx=ctx
        self.X,self.U,self.V,self.key,self.ratios=X,U,V,key,ratios
        self.full=need<<ctx.t
        assert ctx.G%self.full==0
        # Prepare linked prime chunks for greedily extending the divisor range.
        self.cuts=[1];self.more=[]
        for p,m in ctx.factors:
            e=m-valuation(self.full,p)
            if e:
                assert e>0
                self.cuts.append(self.cuts[-1]*p**e)
                self.more.append((p,e))
        assert self.cuts[-1]*self.full==ctx.G
    def extra(self,D,target):
        bound=target//self.V
        i=bisect_right(self.cuts,bound)-1
        assert i>=0
        c=self.cuts[i]
        if i<len(self.more):
            p,e=self.more[i]
            lo=0;hi=e
            z=bound//c
            while lo+1<hi:
                mid=(lo+hi)//2
                if p**mid<=z:lo=mid
                else:hi=mid
            return c*p**lo
        # The remaining factor D/G is much smaller than the factorial.
        left=bound//c
        rem=D//self.ctx.G
        word=1
        for p,e in self.ctx.factors:
            if rem==1:break
            while rem%p==0:
                if word*p>left:return c*word
                word*=p;rem//=p
        assert rem==1
        return c*word
    def downward(self,D,z):
        c=self.extra(D,z)
        u=z//c
        assert u>=self.V and z<=c*(self.V<<self.ctx.t)
        if self.ratios:
            e=(u//self.V).bit_length()-1
            r=self.V<<e
            for a,b in reversed(self.ratios):
                if r*a<=u*b:
                    assert r%b==0
                    r=r//b*a
        else:
            r=cyclic(self.key,R(z,c))
        return c*r
    def round(self,D,z,mirrored):
        assert 1<=z<=D
        if mirrored:
            y=(D*R(self.X+1,self.X))/z
            a=self.downward(D,y)
            assert D%a==0
            x=D//a
        else:x=self.downward(D,z)
        assert 1<=x<=z and D%x==0 and (self.X+1)*x>=self.X*z
        return x

class Setup:
    def __init__(self,k):
        assert 50<=k<=8192
        K=k-1;H=k//2
        self.k=k;self.t=K.bit_length()
        self.primes=[p for p in range(2,k) if prime(p)]
        self.M=M=factorial(K)
        self.N=k*M
        self.factors=[]
        for p in self.primes:
            E=0;d=p
            while d<k:
                E+=max(1,k//d-1);d*=p
            self.factors.append((p,E))
        self.G=G=prod(p**e for p,e in self.factors)
        self.nets=[]
        pi=len(self.primes)
        B=self.B=1<<k.bit_length()
        self.radices=[]
        if k<4096:
            for c,row in enumerate(DATA):
                if len(row)==2:
                    e,xs=row;X=1<<e
                    U,V=prod(xs[::2]),prod(xs[1::2])
                    full=U*V
                    pairs=tuple(zip(xs[::2],xs[1::2]))
                else:
                    X,e,a,b,fac=row
                    prododd=prod(p**j for p,j in zip(fac[::2],fac[1::2]))
                    U=1+((prododd-1)>>a);V=1<<b
                    full=prododd<<(b-a)
                    pairs=()
                if G%(full<<self.t):continue
                self.nets.append(Net(self,X,U,V,full,c,pairs))
            T=1;W=lcm(*range(1,k))
            for i in range(3):
                b=next(j for j in range(H,1,-1) if G%(W*T*j)==0)
                self.radices.append((T,b));T*=b
            self.radices.append((T,K));T*=K
            self.s=max(3,k//18)
            self.g=2 if k!=53 else 3
            self.J=(k-pi-2*self.s-8-self.g+1)//2
        else:
            ell=k.bit_length()-1
            e,xs=json.loads((Path(__file__).resolve().parents[1]/'tail/dyadic.json').read_text())[str(1<<ell)]
            pairs=tuple((x*x,x*x-1) for x in xs)
            U,V=prod(a for a,b in pairs),prod(b for a,b in pairs)
            self.nets=[Net(self,1<<e,U,V,U*V,-1,pairs)]
            T=1;b=1<<(ell-3)
            while T<2000*k*V:self.radices.append((T,b));T*=b
            self.s=(k+15)//16;self.g=1;self.J=(k+3)//4
        # Use the certified rank bounds, even when a specific input admits a larger
        # D_i. Maximizing precision greedily on the actual D_i can invalidate a later
        # cutoff. The verification proves one successful sequence of caps.
        if k<4096:
            L=39*k//100
            E=1
            for p in self.primes:
                w=p
                while w<k:
                    if 0<k%w<L:E*=p**((L-1-k%w)//w)
                    w*=p
            def rank(j):
                bound=K+1
                if k>=160 and k**(8*(L-pi-self.s+1))>=E:bound=k**8
                else:
                    t=L-pi-j
                    while bound**t<E:bound*=2
                    left=k
                    while left<bound:
                        md=(left+bound)//2
                        if md**t>=E:bound=md
                        else:left=md+1
                return max(M//bound,M//comb(K,L-1))
            self.ranks=[rank(i) for i in range(self.s)]
        else:self.ranks=[M//k**7]*self.s
        self.ranks += [M//comb(K,H)]*self.J
        self.T=T
        self.nets.sort(key=lambda row:-row.X)
        h=H-1-B//32
        C=max(M//comb(K,h),M//(M&-M))
        mod=lcm(*range(1,32))
        floor=32*31*(k+3*T+C+pi*isqrt(M))
        self.S0=mod*((floor+mod-1)//mod)
        self.A=[M]
        for i in range(K):self.A.append(self.A[-1]*(i+1)//(K-i))
        assert self.A==self.A[::-1] and self.S0<=M

    def run(self,n,exe,*,return_terms=False):
        k=self.k;K=k-1;M=self.M;S0=self.S0;B=self.B
        assert n>=self.N
        def qualifies(t):
            r=n*t%(B*S0)
            return min(r,B*S0-r)*32<=B*S0
        q=next(t for t in range(1,32)if qualifies(t))
        S=S0//q
        r=(2*n-S*K)//(2*S)
        assert r>=1 and abs(2*(n-r*S)-k*S)<=S
        with Popen([exe],stdin=PIPE,stdout=PIPE,text=True) as tool:
            print(k,format(n,'x'),format(r,'x'),file=tool.stdin,flush=True)
            Ds=[int(tool.stdout.readline(),16) for i in range(k)]
            ordinary=range(r,r+k)
            if k<=100:
                W=prod(ordinary)
                assert all(Ds[i]==gcd(M,W//z) for i,z in enumerate(ordinary))
            c=[1]*k
            free=set(range(k))
            for p in self.primes:
                start=(-r)%p
                i=max(range(start,k,p),key=lambda j:valuation(r+j,p))
                c[i]*=p**valuation(self.A[i],p)
                free.discard(i)
            assert all(Ds[i]%self.G==0 for i in free)
            s,g,J=self.s,self.g,self.J
            L=39*k//100
            ends=[]
            for locs in (range(L), range(k-L,k)):
                ends.append(sorted([j for j in locs if j in free],key=lambda j:-Ds[j])[:s])
            pairs=list(zip(*ends))
            assert len(pairs)==s
            for a,b in pairs:free.difference_update((a,b))
            natural=[i for i in range(0,K,2) if i in free and i+1 in free]
            reserved=[]
            for i,(P,b) in zip(natural,self.radices):
                reserved.append((i,P,b))
                free.difference_update((i,i+1))
                c[i],c[i+1]=b*P,P
            assert len(reserved)==len(self.radices)
            positions=sorted(free)
            assert len(positions)>=2*J+g-1
            pairs+=list(zip(positions[:J][::-1],positions[-J:]))
            T=self.T
            A=S0//(1<<(q.bit_length()-1))
            R0=S-sum(c)
            Y=n-r*S-sum(i*m for i,m in enumerate(c))-T//2
            seen=set()
            stages=0
            for step,(i,j) in enumerate(pairs):
                assert 2*R0>=A>=R0 and 0<=Y<=k*R0
                if 2*k*A<=T-2:break
                exterior=step<s
                if exterior:
                    assert 20*abs(2*Y-k*R0)<=2*k*R0
                    f=16 if step+1<s else (4*k+g-1)//g
                else:
                    assert 2*abs(2*Y-(i+j)*R0)<=(j-i)*R0
                    f=2
                center=R(k,2) if step+1<s else R(sum(pairs[min(step+1,len(pairs)-1)]),2)
                D=self.ranks[step]
                assert D<=min(Ds[i],Ds[j])
                def allowed():
                    for net in self.nets:
                        X=net.X
                        if (f-1)*A<2*X:continue
                        if exterior and X<60*(f-1):continue
                        if not exterior and X*(g+2*(step-s))<16*k:continue
                        def good(U,V):
                            return (32 if exterior else 16)*V<=A and A*U<=D
                        if good(net.U,net.V):return net,False
                        if not net.ratios and good(net.V,2*net.U):return net,True
                    raise ValueError((k,q,step,A.bit_length()))
                net,mirror=allowed()
                X=net.X
                seen.add((net.key,mirror))
                rho=R((f-1)*A,X)
                v=(Y-i*R0-(center-i)*rho)/(j-i)
                u=R0-rho-v
                assert min(u,v)>=R(A,32 if exterior else 16)
                for index,increment in ((i,u),(j,v)):
                    assert c[index]==1
                    c[index]=net.round(Ds[index],1+increment,mirror)
                    R0-=c[index]-1
                    Y-=index*(c[index]-1)
                A=A*f//X
                stages+=1
            assert 0<=Y<=k*R0 and 2*k*R0<=T-2
            delta=Y+T//2
            digits=[]
            for i,P,b in reserved:
                e=R0//P%b
                digits.append(e)
                delta-=(i+1)*P*e
            assert 0<=delta<T and digits[-1]==0
            for (i,P,b),e in zip(reserved,digits):
                a=delta//P%b
                c[i],c[i+1]=(b-a)*P,(1+a+e)*P
            assert all(x>0 and D%x==0 for D,x in zip(Ds,c))
            assert sum(c)==S and sum(i*m for i,m in enumerate(c))==n-r*S
            print(*(format(v,'x') for v in c),file=tool.stdin,flush=True)
            result=tool.stdout.readline().split()
            assert tool.wait()==0 and result[0]=='PASS'
            if k<=100:assert lcm(*(m*x for m,x in zip(c,ordinary)))==W
            if return_terms:return r,tuple(m*x for m,x in zip(c,ordinary))
            print('k',k,'sum bits',n.bit_length(),'q',q,'steps',stages,'nets',len(seen),
                  'mirror',any(v for _,v in seen),'LCM bits',result[1],'PASS',flush=True)
            return q

if __name__=='__main__':
    for arg in sys.argv[2:]:
        setup=Setup(int(arg))
        setup.run(setup.N,sys.argv[1])
        # Force denominator 31, since 1/31 lies just beyond 1/32.
        base=setup.S0*setup.B
        assert setup.run((setup.N//base+1)*base+base//31,sys.argv[1])==31
        if setup.k<=160:
            setup.run(setup.N*(1<<173)+1,sys.argv[1])
    print('PASS all direct diagnostic targets')
