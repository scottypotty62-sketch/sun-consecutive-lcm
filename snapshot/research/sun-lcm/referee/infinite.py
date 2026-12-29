"""Independent arithmetic checks used by the elementary minimum and the infinite range.
All interval endpoints are compared by integer powers. See REPORT.md for induction."""
import json
from fractions import Fraction as Q
from math import factorial, prod, isqrt
from pathlib import Path

if not __debug__:raise RuntimeError('Use assertions')

def prime(x):
    return x>=2 and all(x%t for t in range(2,isqrt(x)+1))
def part(x,p):
    y=1
    while x%p==0:
        x//=p
        y*=p
    return y

def thresholds():
    for k in range(3,64):
        m=k+sum(part(factorial(k),p)-1 for p in range(2,k+1) if prime(p))
        assert m+2<=2**k
    assert 3**5 < 2**8 and 66**5 <= 2**(64-10)
    assert 67**5<2*66**5
    count=0
    for k in range(1,16384):
        count+=prime(k)
        if k>=4096:assert Q(count,k)<=Q(4,25)
    assert Q(2,25)+Q(2,25*16384)+Q(1,13)<=Q(4,25)
    assert (1<<14)//2==1<<13
    print('PASS minimum and counting estimates')
def dyadic():
    blocks=json.loads(Path('tail/dyadic.json').read_text())
    for ell in [12,13,14]:
        k=1<<ell
        e,rows=blocks[str(k)]
        assert e==4*(ell+1)
        X=1<<e
        nu=X+1;de=X
        for x in rows:
            q=x*x
            assert x>=2 and q*de<=(q-1)*nu
            nu*=q;de*=q-1
        assert nu>=2*de
        U=nu//(X+1);V=de//X
        assert U>=V>=X and U**20<=1<<(7*k)
        assert factorial((k-1)//2)%(U*V*(1<<(ell+1)))==0
        print('PASS dyadic',k,'pairs',len(rows),'bits(U)',U.bit_length())
def poly(roots):
    a=[1]
    for r in roots:
        row=[0]*(len(a)+1)
        for i,x in enumerate(a):
            row[i]-=r**2*x
            row[i+1]+=x
        a=row
    return a

def large():
    factorsA=[2,16,21,25];factorsB=[5,14,23,24]
    assert len(set(factorsA+factorsB))==8
    C=1210809600
    assert [b-a for a,b in zip(poly(factorsA),poly(factorsB))]==[C,0,0,0,0]
    scale=Q(213,200)
    assert (scale**2-1)*70**2>=625
    assert (scale+Q(1,70))**8<2 and (Q(27,25))**8<2
    assert C<2**32
    # Cost for small s using the exact triples.
    small=[]
    for s in range(1,19):
        t=1<<s
        x=isqrt(t)+1
        assert t<=x*x-1<=2*t
        if s<=6:
            assert factorial(10)%(x*(x-1))==0 and factorial(10)%(x*(x+1))==0
        else:
            small.extend([x-1,x,x+1])
    assert max(small)==514 and len(set(small))==len(small)
    for lo,hi,stride,floor,ceil,delta in [
        (19,34,6,Q(708,10),260,Q(68,100)),
        (35,43,2,Q(280),568,Q(18,100)),
        (44,64,1,Q(610),3500,Q(9,100))]:
        assert floor**8<C*(1<<lo) and C*(1<<hi)<ceil**8
        assert (1+delta)**8<1<<stride and scale*floor*delta>51
    assert scale*260+26<304 and scale*568+26<631
    fixed=4*6*10+4*514+12*304+4*631
    assert fixed==8468
    assert fixed+2*(scale*3500+26)+32<2**14-1
    assert 64*(64+67)<Q(7,20)*2**15
    assert (1+Q(4,64))**2<2
    # Directly instantiate 15..24 inclusive, beyond which the same estimates apply by induction.
    for ell in range(15,25):
        e=4*(ell+1);k=1<<ell;X=1<<e
        U=V=1
        groups={}
        for s in range(e,0,-1):
            if s<=18:
                u=(isqrt(1<<s)+1)**2;v=u-1
            else:
                y8=C<<s
                qscale=scale**8*y8
                q=1
                while q**8<qscale:q*=2
                w=q//2
                while w:
                    if (q-w)**8>=qscale:q-=w
                    w//=2
                assert (q-1)**8<qscale<=q**8
                if s==e:largest=q
                u=prod(q*q-b*b for b in factorsB)
                v=prod(q*q-a*a for a in factorsA)
                stride=6 if s<=34 else 2 if s<=43 else 1
                group=groups.setdefault((stride,s%stride),set())
                for x in factorsA+factorsB:
                    for term in (q+x,q-x):
                        assert term>0 and term not in group
                        group.add(term)
            assert v<=(u-v)*(1<<(s+1)) and (u-v)*(1<<s)<=v
            assert X*u*V<=(X+1)*U*v
            U*=u*u;V*=v*v
        assert U**20<=1<<(7*k) and X<=V<=U and 2*V*X<=(X+1)*U
        assert fixed+2*(largest+25)+2*(ell+1)<=(k-1)//2
    print('PASS polynomial identity, pairwise disjoint lists and infinite estimates')
def estimates():
    k=4096;ell=12
    # If 2^ell<=k<2^(ell+1), each linear bound below holds by doubling the left
    # when ell increases while the right multiplies by at most two.
    for a,b,c in [
        (Q(1,20),2,13),   # .35k+11+2(ell+1)<=.40k
        (Q(3,5),2,1),     # .40k<=k-2ell-1
        (Q(1,2),1,2),     # v2(M)>=k/2
        (Q(1,10),7,7),    # k^7<=2^(.1k)
        (Q(1,20),0,13), (Q(1,4),1,1)]:
        assert a*k>=b*ell+c
        assert b>=0 and c>=0
    assert 2**(4*(ell+1))>=240*2**(ell+1)
    assert ell-3>=9 and Q(2,5)/(ell-3)<=Q(1,20)
    assert Q(39,100)*k-Q(4,25)*k-k//16-1>=Q(4,25)*k
    assert Q(1,2)*k-1-Q(4,25)*k-2*(k//16+1)>=Q(1,20)*k
    assert k-Q(4,25)*k-2*(k//16+1)-Q(1,10)*k>=k//2+2
    assert (ell-1)*(k-1)>=8*k
    assert Q(7,16)*k-Q(3,2)>=Q(k-1,3) and 9>=8
    assert factorial(31)<1<<113 and 32*31*5+1<=1<<13
    assert Q(25,4)<7 and (3*ell+1)>=32
    assert Q(1,16)<=Q(1,4)
    assert Q(6,61)*Q(1,2)-Q(1,60)>Q(1,32)
    # Initial residual and exact correction constants.
    assert Q(1,100)+Q(1,31)+Q(1,186*50)<Q(1,20)
    assert all(31*(1<<(q.bit_length()-1))>=16*q for q in range(1,32))
    print('PASS uniform range constants')
if __name__=='__main__':
    thresholds();dyadic();large();estimates()
