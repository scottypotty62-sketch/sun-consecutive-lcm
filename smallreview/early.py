"""Independent elementary checks for thresholds and k=3,...,9."""
from math import gcd,lcm,isqrt,factorial,prod
from itertools import combinations_with_replacement
from time import process_time
from union import check

def divisors(n):
    a=[];b=[]
    for x in range(1,isqrt(n)+1):
        if n%x==0:
            a.append(x)
            if x*x!=n:b.append(n//x)
    return a+b[::-1]

def part(p,n):
    ans=1
    while n%p==0:
        ans*=p;n//=p
    return ans

def powers(k):
    return {p:part(p,factorial(k)) for p in range(2,k+1) if len(divisors(p))==2}

def thresholds():
    minima=[]
    for k in range(3,23):
        ps=powers(k)
        N=k+sum(v-1 for v in ps.values())
        check(prod(ps.values())==factorial(k) and N<=2**k-2,'minimum bound')
        # Also check the independent digit argument using all proposed menus.
        A=0
        for j in reversed(range(1,k+1)):
            q=factorial(k)//factorial(j)
            h=ps.get(j+1,1)
            digits=sorted({h}|{a*q for a in range(1,j+1)})
            check(digits[0]==h and all(factorial(k)%d==0 and d%h==0 for d in digits),'digit divisibility')
            check(all(v-u<=1+A for u,v in zip(digits,digits[1:])),'initial gap')
            A+=digits[-1]-digits[0]
        check(A>=factorial(k)-1,'factorial length')
        minima.append(N)
    check(minima==[6,13,18,33,40,153,226,375,386,1317,1330,2397,2984,33705,33722,72323,72342,269451,282868,545123],'threshold list')
    return minima

def run(k,N,P,C,M):
    # Cover any gap between the initial and asymptotic regimes directly.
    bound=(k-1)*M
    if bound>factorial(k):
        required=set(range(N,bound))
        for start in range(1,3 if k==3 else 2):
            W=prod(range(start,start+k))
            for xs in combinations_with_replacement(divisors(W),k):
                if lcm(*xs)==W:required.discard(sum(xs))
        check(not required,('early exception',required))
    caps=[prod(abs(i-j) for j in range(k) if i!=j) for i in range(k)]
    periods=[C] if k>=8 else [s for s in divisors(C) if k<=s<=M]
    all_n=(1<<(P*C))-1
    done=0
    for r in range(P):
        u=[gcd(P,r+i) for i in range(k)]
        must=[1]*k
        for p in powers(k):
            if p>=k:continue
            weight=max(part(p,t) for t in u)
            for i in range(k):
                if part(p,u[i])==weight:must[i]*=part(p,caps[i])
        bottom=sum(must)
        if bottom>M:continue
        T=M-bottom
        shift=sum(i*w for i,w in enumerate(must))
        dp={0:1}
        for i,scale in enumerate(must):
            cap=caps[i]
            if k<8:cap=lcm(cap,prod(u)//u[i])
            inc=[x-scale for x in divisors(cap) if x%scale==0 and x-scale<=T]
            ndp={}
            for a in inc:
                delta=i*a
                for q,word in dp.items():
                    if a+q<=T:ndp[a+q]=ndp.get(a+q,0)|(word<<delta)
            dp=ndp
        for S in periods:
            bits=dp.get(S-bottom,0)
            if not bits:continue
            m=P*S
            arc=bits<<(r*S+shift)
            check((bits.bit_length()-1)+shift<(k-1)*S,'moment bound')
            unit=(arc|arc>>m)&((1<<m)-1)
            done|=unit*(all_n//((1<<m)-1))
    check(done==all_n,('uncovered classes',k,P*C-done.bit_count()))
    print('PASS',k,'N',N,'period',P*C,'tail',bound,'cpu',round(process_time(),3),flush=True)

if __name__=='__main__':
    Ns=thresholds()
    print('verified minima and initial intervals for k=3..22',Ns)
    settings=[(12,120,10),(12,72,18),(12,240,24),(60,60,60),(60,120,120),(120,720,720),(60,1575,1575)]
    for k,spec in enumerate(settings,3):run(k,Ns[k-3],*spec)
