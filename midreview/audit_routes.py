"""Short exact cross-check of the reduced schedules used by Lean.

Input rows are witnesses. This script checks the symbolic inequalities
directly against the independent raw divisor profiles, without using the
compressed sector certificates or the site-to-grid assignment.
"""
from bounds import init, moduli, read_profiles, TABLE, DEFAULT
from enumerate import common
from pathlib import Path
from math import lcm, factorial
from fractions import Fraction as Q
from functools import lru_cache
import json

@lru_cache(None)
def profile(k,weak=False):
    if k==17:
        F=common(k)
        fields={lcm(F//13 if weak and 4<=i<=12 else F,
                    factorial(i)*factorial(k-1-i))for i in range(k)}
    elif k==18:
        F=common(k)
        fields={lcm(F//17 if weak and i not in (0,4,13,17) else F,
                    factorial(i)*factorial(k-1-i))for i in range(k)}
    elif k==21: fields={common(21)}
    elif k<21:
        fields={lcm(common(k),factorial(i)*factorial(k-1-i))for i in range(k)}
    else: fields=set(moduli(k))
    return [min(Y[f][j] for f in fields) for j in range(min(len(Y[f])-1 for f in fields))]

def verify(k,m,src,hit=0):
    size,P,s,g,J,D=src['shape']
    K=k-1
    if k>=23:
        S,lam,Q0,p,*_=init(k,m)
    elif k==17:
        cases={x[0]:x[1:]for x in json.loads(Path('plan17.json').read_text())}
        T,W,p,a,b,Dmin,weak=cases[m]
        assert 0<W and 0<=a<=100 and 0<=b<=100 and 0<=Dmin<=T
        S=T-Dmin
        lam,Q0=Q(a,100),Q(b,200)
        assert weak==int('variants' in src)
        if weak:assert len(src['variants'])==s+J+1 and 0<=hit<=s+J
        else:assert hit==0
    elif k==18:
        cases={x[0]:x[1:]for x in json.loads(Path('plan18.json').read_text())}
        T,W,p,a,b,Dmin=cases[m]
        assert 0<W and 0<=a<=100 and 0<=b<=100 and 0<=Dmin<=T
        S=T-Dmin
        lam,Q0=Q(a,100),Q(b,200)
        assert len(src['variants'])==s+J+1 and 0<=hit<=s+J
    elif k==19:
        cases={x[0]:x[1:]for x in json.loads(Path('plan19.json').read_text())}
        S,W,p,a,b=cases[m]
        assert 0<W and 0<=a<=100 and 0<=b<=100
        lam,Q0=Q(a,100),Q(b,200)
    else:
        p,a,b,*_=json.loads(Path(f'params{k}.json').read_text())[str(k)][str(m)]
        S=m*{20:37<<28,21:1<<35,22:1<<38}[k]
        lam,Q0=Q(a,100),Q(b,200)
    X=profile(k)
    assert size==k and P==p and S==src['start']
    assert 0<s and 0<g and 0<J
    standard=D+2*s+2*P+2<=k
    extra=(k,P,s,D)==(21,8,1,2) or (k==20 and P<=8 and s<=2 and D==2)
    strong=(k==19 and s==2 and ((P==7 and D<=3)or(P in (5,6) and D<=4)))
    short=k==18 and s<=2 and P in (5,6) and D<=4
    small=k==17 and s<=2 and P in (4,5) and D<=4
    assert standard or extra or strong or short or small
    assert 2*s+P+4+2*J+g<=k+1
    d0,d1,L,U=(2,28,128,1660) if k<33 else (4,41,256,2658)
    if k==17:
        d0,d1,L,U=2,15,128,745 if weak and hit==0 else 1450
        assert D<=4
    if k==18:
        d0,d1,L,U=2,16,128,1660 if hit==0 else 3300
        assert D<=4 and common(k)==common(19)
    if k==19:
        d0,d1,L,U=2,17,128,3300
        assert D<=4
    if k==20:
        d0,d1,L,U=2,18,120,4000
        assert D<=4
    assert d0<=D<=10 and K-2*s-1<=d1
    cap=(U-L-2)*D//K
    seq=src['variants'][hit]if 'variants'in src else src['rows']
    rows=[[Q(x)for x in row]for row in seq]
    assert s<len(rows)<=s+J
    assert rows[0][:3]==[S,lam*S,Q0]
    bins=0
    for j,r in enumerate(rows):
        if k in (17,18):X=profile(k,hit==j+1)
        A,V,q,d,E,a,b,t,c,l,h,first,last=r
        A1,V1,q1=rows[j+1][:3]if j+1<len(rows)else(cap,0,0)
        assert A.denominator==1 and 0<=V<=A
        assert 0<=q<=Q(1,2) and 0<=q1<=Q(1,2)
        assert 0<=t<=1 and min(a,b,d,E)>=0
        rho=d*E
        assert V1<=rho and rho+E<A1+1
        assert a*(A+2-rho)+2*b<=E
        assert 1<=l<=1+t*V-c*rho and l<=h
        if j==0:
            assert t*(K-P)<=q*K-P
        else:
            assert t<=q
        distance=d*(1-2*q1)-q1
        assert distance>=0
        if j<s:
            assert c>=1 and h>=1+(1-t)*A
            if k==17 and hit==j+1:
                assert weak and s==2
                # If one endpoint is in [4,12], the initial pair
                # width is <=12 and the second width is <=11.
                if j==0:assert P-3<=distance*(14-P)
                else:assert 11-g<=distance*g
            elif j+1<s:assert P+1<=distance*(K-2*(j+1)-P)
            else:assert K-2*j-g<=distance*g
        else:
            assert c>=0 and K-2*s<=c*(g+2*(j-s)) and h>=1+A
        u,v=int(first),int(last)
        assert u==first and v==last and 0<=u<=v<len(X)
        assert (1<<u)<=l and h<=(2<<v)
        for index in range(u,v+1):
            z=min(h,2<<index)
            assert z<=(1+X[index])*(a*z+b)
            bins+=1
    return len(rows),bins

if __name__=='__main__':
    Y=read_profiles('profile.out')
    data=json.loads(Path('routes.json').read_text())
    assert sorted(map(int,data))==list(range(23,50))
    n=r=b=0
    for k in range(23,50):
        cases=data[str(k)]
        if k>=33:assert sorted(map(int,cases))==list(range(1,1+TABLE.get(k,DEFAULT)[2]))
        for m,item in cases.items():
            rows,bins=verify(k,int(m),item)
            n+=1
            r+=rows
            b+=bins
    print(n,'routes,',r,'ordinary rows,',b,'direct interval checks against profile.out')
    if Path('extras.out').exists():
        Y.update(read_profiles('extras.out'))
        if Path('routes17.json').is_file():
            data=json.loads(Path('routes17.json').read_text())['17']
            v=[verify(17,int(m),src,h)for m,src in data.items()for h in range(len(src.get('variants',[None])))]
            print('Length 17',len(data),'jobs,',len(v),'variants,',sum(x for x,_ in v),'rows,',
                sum(y for _,y in v),'direct interval checks against extras.out')
        if Path('routes18.json').is_file():
            data=json.loads(Path('routes18.json').read_text())['18']
            v=[verify(18,int(m),src,h)for m,src in data.items()for h in range(len(src['variants']))]
            print('Length 18',len(data),'jobs,',len(v),'variants,',sum(x for x,_ in v),'rows,',
                sum(y for _,y in v),'direct interval checks against extras.out')
        for k in (19,20,21,22):
            cases=json.loads(Path(f'routes{k}.json').read_text())[str(k)]
            v=[verify(k,int(m),item)for m,item in cases.items()]
            print('Length',k,len(v),'routes,',sum(x for x,_ in v),'rows,',
                sum(y for _,y in v),'direct interval checks against extras.out')

