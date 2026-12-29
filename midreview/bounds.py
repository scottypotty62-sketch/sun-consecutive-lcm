"""Independent checking of the rational choices in the constructor tables.

No coefficient, profile, interval or feasibility claim from an implementation
is imported. The purely numerical inputs are checked as proposed witnesses.
"""
from constants import *
from make_input import profiles
from math import floor,ceil,lcm
from functools import lru_cache
import time,sys
Q=Fraction
HALF=Q(1,2)
TABLE={33:(2,1,10,140,16,15),34:(2,2,8,155,16,15),35:(3,1,8,135,8,16),
    36:(3,2,8,135,8,16),41:(3,2,9,135,8,24),47:(3,1,8,135,8,30)}
DEFAULT=(3,1,7,95,5,25)
PLANS=read_plans()

def proposals():
    out={}
    for name in ('integer','intermediate'):
        raw=json.loads((getbase()/'constructor'/(name+'.json')).read_text())
        for k,group in raw.items():
            k=int(k)
            assert k not in out
            out[k]={int(m):[tuple(Q(x)for x in row)for row in rows] for m,rows in group.items()}
    assert sorted(out)==list(range(23,50))
    return out

def init(k,m):
    K=k-1
    M=factorial(K)
    pi=len(primes(k))
    if k<=32:
        base,scales=PLANS[k]
        nu,s,g,d,pct=scales[m]
        lam100,q200=rowpars(k,m)
        return base*m,Q(lam100,100),Q(q200,200),pi-nu,s,g,d,Q(pct,100)
    s,g,w,y,d,pct=TABLE.get(k,DEFAULT)
    beta=Q(y,1000)
    power=1
    while power*w*2<=k*(w+1):power*=2
    t=HALF+Q(power,w+1)
    assert 0<t<K*HALF and K*HALF+t<power
    # Maximize the cap over every possible actual site directly.
    C2=max(factorial(i)*factorial(K-i)for i in range(k) if abs(2*i-K)<=2*t)
    h=ceil(K*HALF-t)
    assert C2==factorial(h)*factorial(K-h)
    Co=M>>valuation(M,2)
    err=pi*isqrt(M)+k+2*2658
    C=max(C2,Co)+err
    Z=max(t*C2,K*HALF*Co)+K*HALF*err
    unit=lcm(*range(1,w+1))
    lower=w*(Z+beta*K*C)/(beta*K-HALF)
    base=ceil(lower/unit)*unit
    assert base<=M and m in range(1,w+1) and base%m==0
    S=base//m
    assert S>C
    lam=Q(S-C,S)
    q=HALF-(HALF*S+Z)/(K*(S-C))
    assert 0<q<HALF and q*K>pi
    return S,lam,q,pi,s,g,d,Q(pct,100)

def read_profiles(filename):
    out={}
    for row in Path(filename).read_text().splitlines():
        F,tau,*Y=map(int,row.split())
        assert F not in out and F>1 and len(Y)==F.bit_length()
        small=F;count=1
        for p in primes(50):
            n=valuation(small,p)
            small//=p**n
            count*=n+1
        assert small==1 and tau==count and min(Y)>=1
        out[F]=tuple(Y)
    return out

def moduli(k):
    K=k-1
    G=common(k)
    # Compare the two definitions of G term by term.
    pprod=1
    for p in primes(k):
        t=p
        while t<k:
            pprod*=p**max(1,k//t-1)
            t*=p
    assert G==pprod
    assert G%common(23 if k<=32 else 32)==0
    return [lcm(G,factorial(i)*factorial(K-i)) if k<=32 or k in (33,34,37) else G for i in range(k)]

@lru_cache(None)
def geometry(k,P,s,g,d,eta):
    # Superset of all possible positions. Exterior skipped seats on
    # both sides together require at most P assigned sites.
    K=k-1
    H=k//2
    assert 0<=P<k and d>=1 and 0<eta<HALF
    matching=H-s-P
    assert matching>=2
    for v in range(P+1):
        # A left matching of the interior has at least matching
        # edges after removing up to P-v assigned vertices.
        assert (k-2*s-v)//2-(P-v)>=matching
    Dmin=2*(matching-1)
    # The first and last starts lie between s and K-s-1 inclusive.
    # These are the spacing restrictions in the stronger kernel route.
    lo,top=(2,28) if k<=32 else (4,41)
    assert lo<=Dmin<=10 and Dmin<=K-2*s-1<=top
    J=(k-P-2*s-4-g+1)//2
    assert J>=1 and g>0 and k-P-2*s-4-2*J+1>=g
    seq=[]
    for j in range(s):
        seq.append([(j+u,K-j-v)for u in range(P+1) for v in range(P-u+1)])
    for l in range(J):
        seq.append([(p,q)for p in range(s,K-s+1) for q in range(p+g+2*l,K-s+1)])
    assert all(seq)
    assert all(0<=p<q<=K for layer in seq for p,q in layer)
    deltas=[]
    for t in range(len(seq)):
        if t<s-1:
            qn=eta
            delta=(qn+Q(1+P,K-P-2*(t+1)))/(1-2*qn)
        elif t==s-1:
            qn=Q(1,2+d)
            delta=(Q(K-2*t,g)-1+qn)/(1-2*qn)
        elif t<len(seq)-1:
            qn=Q(1,2+d);delta=Q(1,d)
        else:
            qn=Q(1,2+d);delta=Q(0)
        if t<len(seq)-1:
            # For p',q' next, enough that each outward displacement
            # p'-p and q-q' is <= (delta*(1-2qn)-qn)*(q'-p').
            # Both distances suffice even if the current sites lie
            # entirely on one side of the new desired interval.
            x=delta*(1-2*qn)-qn
            assert x>=0
            if t>=s:
                # Expansion of the nested pair makes p'-p,q-q' <= -1.
                assert x==0
                assert all(s<=p and q<=K-s for p,q in seq[t+1])
            else:
                for u,v in seq[t+1]:
                    assert v>u
                    # For fixed (u,v), smallest possible p is at least t,
                    # largest possible q at most K-t.
                    assert max(u-t,K-t-v)*x.denominator<=(v-u)*x.numerator
        deltas.append((delta,qn))
    return Dmin,seq,deltas

@lru_cache(None)
def finish(k,Dmin):
    L,U,Dmax=(128,1660,30) if k<=32 else (256,2658,47)
    K=k-1;N=(U-L-2)*Dmin//K
    assert 2<=Dmin<=K-1<=Dmax and N>=1
    for p in range(K):
        for q in range(p+Dmin,K):
            D=q-p
            a0=L+1+ceil(Q((2*(K-q)-1)*N,2*D))
            b0=L+1+ceil(Q((2*p+1)*N,2*D))
            T0=a0+b0
            B0=p*T0+D*b0+T0//2
            assert L<=min(a0,b0) and max(a0,b0)<=U
            assert T0<=2*U and 0<=B0<=K*T0
            # The reference real-valued pair totals are affine on the triangle
            # with these three vertices. Distance to each rounded integer is
            # <= (D+1)/(2D) < 1. Check both endpoints directly.
            for R,B in [(0,0),(N,0),(N,K*N)]:
                b=b0+Q(2*B-(2*p+1)*R,2*D)
                a=a0+Q((2*q+1)*R-2*B,2*D)
                assert L+1<=min(a,b) and max(a,b)<=U
                assert a+b==T0+R
                assert (D+1)<2*D
    return N

def ilog(x):
    assert x>=1
    return (x.numerator//x.denominator).bit_length()-1

def step(k,m,t,plan,layer,mu):
    A,lam,Qin,delta,Qout,E,a,b=plan
    rho=delta*E
    assert A.denominator==1 and A>0 and 0<lam<=1 and 0<Qin<HALF
    assert 0<Qout<HALF and delta>=0 and E>0 and min(a,b)>=0
    assert 0<=rho<=lam*A
    assert a*(A+2-rho)+2*b<=E
    K=k-1
    _,_,_,P,s,g,_,_=init(k,m)
    zones={}
    if t==0:
        assert Qin*K>P
        # For each possible exterior endpoint i, compute exact extrema
        # of the unrounded unit shares over all opposite endpoints.
        spans={}
        for p,q in layer:
            for i in (p,q):
                L,U=spans.get(i,(Q(1),Q(0)))
                if i==p:
                    x,y=q-(1-Qin)*K,q-Qin*K
                else:
                    x,y=Qin*K-p,(1-Qin)*K-p
                assert 0<=x<=y<=q-p
                spans[i]=(min(L,x/(q-p)),max(U,y/(q-p)))
        for i,(ll,uu) in spans.items():
            r=min(i,K-i)
            assert 0<=r<=P
            # Also verify the weaker analytical bounds as written.
            low=(Qin*K-(P-r))/(K-(P-r))
            high=1-(Qin*K-r)/(K-r)
            assert 0<low<=ll<=uu<=high<1
            zones[i]=1+lam*A*low-rho,1+A*high
    elif t<s:
        for i in {i for pair in layer for i in pair}:
            zones[i]=1+lam*A*Qin-rho,1+A*(1-Qin)
    else:
        width=min(q-p for p,q in layer)
        assert width>=g+2*(t-s)
        center=Q(K-2*s,g+2*(t-s))
        for i in range(k):
            zones[i]=1+lam*A*Qin-rho*center,1+A
    assert zones
    regions=set()
    for i,(lo,hi) in zones.items():
        assert 1<=lo<=hi<=mu[i],(k,m,t,i,lo,hi,mu[i])
        regions.add((mu[i],lo,hi))
    return regions

def audit(k,cases,Y,check_profiles=True):
    K=k-1;M=factorial(K)
    keys=set(PLANS[k][1]) if k<=32 else set(range(1,TABLE.get(k,DEFAULT)[2]+1))
    assert set(cases)==keys
    mu=moduli(k)
    rows=0; bins=0
    maxima=[]
    need={}
    for m,steps in cases.items():
        A,lam,q,P,s,g,d,eta=init(k,m)
        assert 1<=A<=M
        Dmin,seq,deltas=geometry(k,P,s,g,d,eta)
        cutoff=finish(k,Dmin)
        assert 0<len(steps)<=len(seq)
        for t,tuple8 in enumerate(steps):
            delta,qnext=deltas[t]
            assert tuple8[:5]==(A,lam,q,delta,qnext),(k,m,t,tuple8[:5],(A,lam,q,delta,qnext))
            assert A>cutoff
            zones=step(k,m,t,tuple8,seq[t],mu)
            E,a,b=tuple8[-3:]
            for modulus,lo,hi in zones:
                for index in range(ilog(lo),ilog(hi)+1):
                    upper=min(1<<(index+1),hi)
                    # X>=ceil(z/(az+b)-1) at right endpoint.
                    assert a*upper+b>0
                    threshold=ceil(upper/(a*upper+b)-1)
                    need[modulus,index]=max(threshold,need.get((modulus,index),1))
                    if check_profiles and modulus in Y:
                        assert Y[modulus][index]>=threshold,(k,m,t,modulus,index,Y[modulus][index],threshold,a,b,lo,hi)
                    bins+=1
            A=floor((1+delta)*E)
            lam=delta/(1+delta)
            q=qnext
            rows+=1
        assert 0<=A<=cutoff
        maxima.append((Q(A,cutoff),m,A,cutoff))
    _,worst,cap,stop=max(maxima)
    print(k,len(keys),"plans",rows,"steps",bins,"profile bins",len(set(mu)),"moduli",
        "closest",worst,cap,stop,"max X",max(need.values()),flush=True)
    return rows,bins,need

def main(filename='profile.out',partial=False):
    data=proposals();Y=read_profiles(filename)
    if not partial: assert set(Y)==set(profiles)
    rows=bins=nplans=0
    demand={}
    for k,cases in sorted(data.items()):
        n,b,d=audit(k,cases,Y)
        rows+=n;bins+=b;nplans+=len(cases)
        for key,u in d.items(): demand[key]=max(demand.get(key,1),u)
    print("Checked",nplans,"plans",rows,"steps",bins,"dyadic bounds",
        len(demand),"distinct gaps",len(Y),"available profiles")
    print("Pending modulus tables",len({F for F,j in demand}-set(Y)))
    with open('required.tsv','w') as out:
        for (F,j),x in sorted(demand.items()):
            print(F,j,x,file=out)
    print("All supplied profile bounds held." if not partial else "Partial run only.")
if __name__=='__main__':
    if not __debug__:raise RuntimeError("Enable Python assertions.")
    main(partial='--partial' in sys.argv)
