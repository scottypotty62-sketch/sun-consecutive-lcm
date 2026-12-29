"""Arithmetic cross-check of MidRows and MidLadders, using only the standard library.

The source of each integer witness is its Lean declaration. No observation
from this script is used as a proof in Lean. Run with assertions enabled.
"""
import json
from math import factorial, isqrt, lcm, prod
from pathlib import Path
import re

assert __debug__
HOME = Path(__file__).resolve().parent
f150 = factorial(150)
assert all(f150 % (a*64**12) == 0 for a in range(1, 128))
T = 64**13
assert T == 1 << 78
X, _, u, v, factors = json.loads((HOME/'seven/tail/nets.json').read_text())[24]
F = prod(p**e for p,e in zip(factors[::2],factors[1::2]))
U, V = (F+(1<<(u+1))-1)>>(u+1), 1<<v
assert (X,U,V,F<<(v-u)) == (212497,202717054428064000855051,1<<59,
                             233716851400671639137360109146996736000000)
assert F<<(v-u) <= 2*U*V and f150 % (F<<(v-u+12)) == 0 and U <= T
low = X,U,V

ladders = (HOME/'MidLadders.lean').read_text()
high = {}
for e,a,e1,w,e2 in re.findall(r"theorem check(\d+) : rungs (\d+) (\d+) (\d+) steps(\d+)",ladders):
    assert e == e1 == e2
    e,a,w = map(int, (e,a,w))
    raw = re.search(rf"def steps{e} : List ℕ := \[([\s,\d]+)\]", ladders).group(1)
    xs = [int(x) for x in raw.split(',')]
    X = 1<<e
    U,V = 1,1
    for x in reversed(xs):
        assert x >= 2 and X*V*x*x <= (X+1)*U*(x*x-1)
        U *= x*x
        V *= x*x-1
    assert X*V*2 <= (X+1)*U and 0 < V <= U <= 1<<w
    assert factorial((a-1)//2) % (U*V*4096) == 0
    high[e] = a,w,(X,U,V)
    print('Precision', e, 'pairs', len(xs), 'exponent bound', w, 'starts at', a)
assert sorted(high) == [26,28,32,38,42,46]

counts = [0]
facts = [1]
for i in range(1,4096):
    facts.append(facts[-1]*i)
    counts.append(counts[-1] + (i>1 and all(i%d for d in range(2,isqrt(i)+1))))

def simulate(A,k,M,s,g,R,B,J,hi,w,net):
    """One actual path, checking every step without the exponent shortcuts."""
    i,fast = 0,0
    while A>=1<<65:
        if i<s:
            X,U,V=low
            f=16 if i+1<s else 2048
            assert 32*V<=A and 60*(f-1)<=X and (f>=10 if i+1<s else 4*k<=g*f)
            assert A*U<=M>>(R-78)
        else:
            if A>=1<<(w+4):
                fast+=1
                X,U,V=net
            else:
                X,U,V=low
            f=2
            assert A*U<=M>>(k-1) and 16*V<=A and 16*k<=X*(g+2*(i-s))
            assert fast<=hi
        assert i<s+J and 2*X<=(f-1)*A
        A=f*A//X
        i+=1
        if i==s:
            assert A<<B<=M
    assert 2*k*A+2<=T
    return i

rows = (HOME/'MidRows.lean').read_text()
last=300
lengths=checks=paths=steps=0
for a0,a,c,l,P,pars in re.findall(
        r'theorem tests(\d+) : tests (\d+) (\d+) (\d+) (\d+) ⟨([,\d]+)⟩',rows):
    a0,a,c,l,P=map(int,(a0,a,c,l,P))
    L,g,s,R,N,e,w,hi,lo=map(int,pars.split(','))
    m,w0,net=high[e]
    B=R+13*s-7
    J=hi+lo
    assert last+1==a==a0 and a<=c<4096 and 1<<l<=a and c<1<<(l+1)
    assert m<=a and w==w0 and 18<=e<=w and min(R,w)>=78
    assert counts[c-1]<=P and 100*L<=39*a and min(s,J,g)>0
    assert 13+P+2*s<=a//2 and 2*J+g-1+P+2*s+26<=a and 4*c<=g*2048
    assert c-1+w<=B and N<=B+w+4+(e-1)*hi and w+4<=65+16*lo
    assert N<=(R-78)*(L-P-s+1) and P+s<=L and facts[c-1]<1<<N
    for k in range(a,c+1):
        M=facts[k-1]
        j=k//2-1-(1<<(l+1))//32
        owner=max(facts[j]*facts[k-1-j],M//(M&-M))
        assert owner<<(R+12)<=M and 1<<(2*(R+25))<=M
        base=facts[31]
        S=base*((M>>R)//base)
        assert 0<S and S%lcm(*range(1,32))==0 and S<<R<=M<S<<(R+1)
        assert 992*(k+3*T+owner+counts[k-1]*isqrt(M))<=S
        assert M>>(k-1)<=facts[k//2]*facts[k-1-k//2]
        lengths+=1
        if k in (a,c):
            for d in [1,2,4,8,16]:
                steps+=simulate(S//d,k,M,s,g,R,B,J,hi,w,net)
                paths+=1
    print('Band',a,c,'outer',s,'nested',hi,lo,'excess positions',a-(2*J+g-1+P+2*s+26))
    checks+=1
    last=c
assert last==4095 and checks==13 and lengths==3795 and paths==130
print('PASS',checks,'bands',lengths,'lengths',paths,'endpoint paths',steps,'steps')
