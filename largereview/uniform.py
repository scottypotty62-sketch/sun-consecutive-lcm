"""Check the explicit bases and exact constants of the infinite-range arguments.

The induction steps are mathematical arguments in REPORT.md, not extrapolation
from the examples below. All numerical comparisons are integer or rational.
"""
from math import factorial, prod, comb, isqrt
from fractions import Fraction as F
from itertools import combinations
from certificates import dyadic, pairs
from input import check

alpha=F(213,200)
beta=F(27,25)
C0=1210809600
AS=[2,16,21,25]
BS=[5,14,23,24]

def ceiling(n,d):
    return (n+d-1)//d

def upper_eighth_root(a,b):
    """Least integer x with b x^8 >= a."""
    lo=0; hi=1
    while b*hi**8<a:hi*=2
    while hi-lo>1:
        mi=(lo+hi)//2
        if b*mi**8>=a:hi=mi
        else:lo=mi
    return hi

def q(s):
    target=alpha**8*C0*(1<<s)
    return upper_eighth_root(target.numerator,target.denominator)

def powerset_poly(values):
    # Descending coefficients of the polynomial in z^2.
    return [(-1)**j*sum(prod(S)**2 for S in combinations(values,j)) for j in range(5)]

def prime_argument():
    # Count primes by trial division against smaller primes.
    ps=[]
    extreme=(F(0),None)
    for n in range(2,16385):
        if not any(n%p==0 for p in ps if p*p<=n):
            ps.append(n)
        if n>=4096:
            check(25*len(ps)<=4*n,('sieve',n))
            extreme=max(extreme,(F(len(ps),n),n))
    check(F(4,25)*F(16385,2)+F(16384,13)<=F(4,25)*16384,'induction base')
    check(F(4,50)+F(1,13)<F(4,25),'induction coefficient')
    print('prime proportion through 16384 peak',*extreme)

def positions_and_scales():
    k=4096; ell=12
    check(7*(ell+1)*10<=k and 20*(11+2*(ell+1))<=k,'affine growth')
    check(20*(ell-3)>=8*20 and 5*(2*ell+1)<=3*k,'radix growth')
    check(F(39,100)-F(4,25)-F(1,16)-F(1,k)>=F(4,25),'exterior')
    check(F(1,2)-F(4,25)-F(1,8)-F(3,k)>=F(1,20),'reserve')
    check(F(1,2)+F(2,k)<=1-F(4,25)-F(1,8)-F(2,k)-F(1,10),'nesting')
    check(ell>=10 and 9*(k-1)>=8*k,'factorial density')
    check(F(k-1,2)-1-F(k,16)>F(k-1,3),'two site')
    check(3**2>=2**3 and 2*(ell+2)<=k,'binomial and valuation')
    check(2**k>=k+4,'baseline')
    check(factorial(31)<2**113 and 32*31*5+1<=2**13 and 20*13<=k and 113<=k,'scale')
    check(3*ell+1>=32,'contraction')
    check(2**(3*(ell+1))>=240,'net resolution')
    check(F(1,100)+F(1,31)+F(1,186*50)<F(1,20),'initial error')
    check(F(6,61*2)-F(1,60)>=F(1,32),'allowance')
    check(F(4,25)*7>=1,'rank exponent')
    print('placement, cap, rounding, contraction bases checked at',k)

def constant_checks():
    diff=[u-v for u,v in zip(powerset_poly(BS),powerset_poly(AS))]
    check(diff==[0,0,0,0,C0],('polynomial identity',diff))
    check(len(set(AS+BS))==8 and max(AS+BS)==25 and min(AS+BS)>0,'factors')
    check(C0<2**32 and beta**8<2,'upper ratio')
    check((alpha**2-1)*70**2>=625 and (beta-alpha)*70>=1,'large q bounds')
    check((C0<<19)>70**8,'y19')
    check((C0<<34)<260**8 and (C0<<43)<568**8 and (C0<<64)<3500**8,'last y')
    check(alpha*260+26<304 and alpha*568+26<631,'group endpoints')
    for a,s,d,p in [(F(708,10),19,6,F(68,100)),(280,35,2,F(18,100)),(610,44,1,F(9,100))]:
        check((C0<<s)>a**8 and 2**d>(1+p)**8 and alpha*p*a-1>50,('spacing',s))
    check(64*(64+67)*20<7*(1<<15),'U base')
    # 2 e(e+67) - (e+4)(e+71) = e^2 + 59 e - 284.
    check(64**2+59*64-284>0,'U induction')
    check(4*6*10+4*514+12*304+4*631==8468,'cost')
    check(8468+2*(alpha*3500+26)+2*16<=2**14-1,'cost base')
    check((F(7,5)-1)**2*2**7>4**2 and F(7,5)**2<2,'small spacing base')
    print('PTE polynomial difference',diff)
    print('q endpoint checks',[(s,q(s)) for s in [19,34,35,43,44,64]])

def small_cost():
    rr=[]; parts=[[],[]]
    for s in range(1,19):
        x=1+isqrt(1<<s); v=x*x-1; u=x*x
        check(2**s<=v<=2**(s+1) and u<2**(s+33),('small ratio',s))
        rr.append((u,v))
        for i,y in enumerate([x-1,x+1]):
            if s<=6:check(factorial(10)%(x*y)==0,('ten factorial',s))
            else:parts[i].extend([x,y])
    for row in parts:
        check(len(row)==len(set(row)) and max(row)<=514 and min(row)>=1,'distinct')
    return rr

def explicit(ell):
    e=4*(ell+1)
    X=1<<e
    rr=small_cost()
    groups={}
    for s in range(19,e+1):
        z=q(s)
        left=[z+j for j in BS]+[z-j for j in BS]
        right=[z+j for j in AS]+[z-j for j in AS]
        u=prod(left);v=prod(right)
        check(u-v==C0 and C0*(1<<s)<=v<u<2*C0*(1<<s) and u<2**(s+33),('ratio',s))
        rr.append((u,v))
        m=6 if s<35 else (2 if s<44 else 1)
        groups.setdefault((m,s%m),[]).extend(left+right)
    for key,v in groups.items():
        check(len(v)==len(set(v)) and min(v)>0,('cost packing',key))
    D=8468+2*(q(e)+25)
    check(D+2*(ell+1)<=2**(ell-1)-1,('factorial cost',ell))
    U,V=pairs(X, [p for p in rr[::-1] for _ in range(2)])
    check(X<=V<=U and U.bit_length()<=e*(e+67) and 20*e*(e+67)<7*(1<<ell),'size')
    if ell<=16:check(factorial((1<<(ell-1))-1)%(U*V*(1<<(ell+1)))==0,'example factorial')
    print('sample exponent',ell,'U bits',U.bit_length(),'D',D,'q',q(e))

if __name__=='__main__':
    prime_argument()
    positions_and_scales()
    dyadic()
    constant_checks()
    for ell in (15,16,17,23,30,40,63,100): explicit(ell)
