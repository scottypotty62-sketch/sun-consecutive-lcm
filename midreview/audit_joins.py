"""Recompute the numerical implications of the Lean trees at 18 through 32.

Run in the intermediate review directory with the companion Lean source
directory as the only argument. No generated certificate or Python result is
a premise of the formal proof. This reads the supplied trees directly.
"""
from pathlib import Path
from collections import Counter
from math import factorial, gcd, lcm, prod
from fractions import Fraction
import json,sys,re

def powers(n,p):
    assert n>0
    y=1
    while n%p==0:
        n//=p
        y*=p
    return y

def nums(s):
    return tuple(map(int,re.findall('[0-9]+',s)))

def divides(x,y):
    return x!=0 and y%x==0

def parse(s):
    return iter(re.findall(r'h[0-9]+[LR]*|branch|\.keep|\.test|\.move|[0-9]+',s))

def audit(root,k,ordinary):
    K=k-1
    primes=[p for p in range(2,k) if all(p%i for i in range(2,p))]
    active=[p for p in primes if k!=18 or p!=17]
    cap=[{p:powers(factorial(a)*factorial(K-a),p) for p in primes} for a in range(k)]
    fam=(root/f'SunFamily{k}.lean').read_text().split(f'def family{k} : Family := ')[1].splitlines()[0]
    S,P,u,v,w=nums(fam)[:5]
    assert P==len(active)
    assert 0<S<=factorial(K)<min((u+1)**2,2**w) and factorial(K)<=v**3
    fields,choices=re.findall(r'\[([^\]]+)\]',fam)
    H={p:p**a for p,a in map(nums,re.findall(r'\([0-9, ]+\)',fields))}
    assert sorted(H)==primes and all(h<=k<p*h for p,h in H.items())
    E=u+len(primes)*v
    e0=2 if k==18 else 1
    U=3300 if k<20 else 4000 if k==20 else 1660
    menu={}
    if k<20:
        planned=json.loads(Path(f'plan{k}.json').read_text())
        for key,s in enumerate(re.findall(r'⟨([0-9,]+)⟩',choices),1):
            m,d,b,l,q,*tail=nums(s)
            D=tail[0] if tail else 0
            assert S%d==0 and planned[key-1]==[key,m*(S//d),m,b,l,q,*tail]
            menu[m,d,b,l,q,D]=key
        assert len(menu)==len(planned)
    else:
        data=json.loads(Path(f'params{k}.json').read_text())[str(k)] if k<23 else ordinary[str(k)]
        for m,b in map(nums,re.findall(r'\([0-9, ]+\)',choices)):
            if k<23:
                h,l,q=data[str(m)][:3]
            else:
                rec=data[str(m)]
                assert rec['start']==S*m
                h=rec['shape'][1]
                l,q=100*Fraction(rec['rows'][0][1])/(S*m),200*Fraction(rec['rows'][0][2])
                assert (l,q)==((80,86) if k==25 else (43,83) if k==26 and m==77 else (61,83))
                l,q=int(l),int(q)
            assert h==b
            menu[m,1,b,l,q,0]=m
        if k==22:
            assert set(map(int,data))-set(menu.values())=={10,17,18,30,192}
        else:
            assert len(menu)==len(data)
    stay=next(x for x,key in menu.items() if key==1)
    assert stay[:3]==(1,1,P)
    if k<20:
        assert nums(fam)[5+2*len(primes):7+2*len(primes)]==stay[3:5]
    def enough(x,e,a,c):
        m,d,b,l,q,D=x
        T=m*(S//d)
        C=c+E+k+2*U
        Z=abs(2*a-K)*c+K*(E+k+2*U)
        assert 100*C+l*(T-D)<=100*T,(k,x,e,a,c)
        assert 100*(e*T+m*Z)<=m*(100-q)*K*(T-C),(k,x,e,a,c)
    def base(i,state):
        c=1
        for p in active:
            lo,hi=state[p]
            if divides(hi,H[p]) or (H[p]<abs(2*i-K) and divides(hi,p*H[p])):
                continue
            if p==3 and k<=21 and 9<=i<=K-9 and divides(hi,27):
                continue
            c*=cap[i][p]
        enough(stay,e0,i,c)
    def move(i,state,x,j):
        m,d,b,l,q,D=x
        assert m>0 and d>0 and 0<=j<=K and S%d==0
        assert lcm(*(lo for lo,hi in state.values()))%m==0
        e=e0*d+abs(2*m*j+d*K-m*K-d*2*i)
        assert m*(S//d)<=factorial(K) and e<m*K
        ys={p:(state[p][0]*powers(d,p),state[p][1]*powers(d,p)) for p in active}
        fixed=[p for p,(lo,_) in ys.items() if lo>gcd(lo,m)*max(j,K-j)]
        assert min(P,len(active)+1-len(fixed))<=b
        assert D==0 or (fixed and D<=prod(cap[j][p] for p in fixed))
        for a in range(k):
            c=1
            for p,(lo,hi) in ys.items():
                if a==j:
                    if divides(hi,m*H[p]) or (H[p]<=max(j,K-j) and divides(hi,m*p*H[p])):
                        continue
                else:
                    dist=m*abs(a-j)
                    if dist%lo or (divides(hi,m*H[p]) and divides(hi,dist)):
                        continue
                c*=cap[a][p]
            enough(x,e,a,c)
    trees={}
    if k>=22:
        for file in root.glob(f'SunBranch{k}_*_*.lean'):
            n,lo,hi=nums(file.stem)
            assert n==k
            raw=file.read_text().split(': List Tree := [')[1].split(']')[0].strip().splitlines()
            assert len(raw)==hi-lo
            for i,line in enumerate(raw,lo):
                assert i not in trees
                trees[i]=line
        assert sorted(trees)==list(range(k))
    def branch(state,p,b,test):
        lo,hi=state[p]
        return {**state,p:(p**b,hi) if test else (lo,p**b)}
    counts=Counter()
    leaves=Counter()
    for i in range(k):
        start={p:(1,0) for p in primes}
        states={str(i):start}
        parts={}
        if k<22:
            text=(root/f'SunCase{k}P{i:02}.lean').read_text()
            for x,y,p,b,on in re.findall(r'private def x(\w+) := (?:x(\w+)|\(start family\d+\.fields\))\.map \(refineCell (\d+) (\d+) (true|false)\)',text):
                states[x]=branch(states[y or str(i)],int(p),int(b),on=='true')
            parts=dict(re.findall(r'private def t(\w+) : Tree := (.+)',text))
            trees[i]=text.split('  sole ')[1].splitlines()[0]
        def walk(tokens,state):
            t=next(tokens)
            if t.startswith('h'):
                key=t[1:]
                assert states[key]==state
                sub=parse(parts.pop(key))
                walk(sub,state)
                assert next(sub,None)is None
            elif t in ('branch','.test'):
                p,b=int(next(tokens)),int(next(tokens))
                walk(tokens,branch(state,p,b,False))
                walk(tokens,branch(state,p,b,True))
            elif t=='.keep':
                counts[1]+=1
                leaves["kept"]+=1
                base(i,state)
            else:
                assert t=='.move'
                if k<20:
                    x=tuple(int(next(tokens)) for _ in range(6 if k==18 else 5))
                    if k==19:x+= (0,)
                    j=int(next(tokens))
                else:
                    m,j,b=(int(next(tokens)) for _ in range(3))
                    x=next(v for v in menu if v[:3]==(m,1,b))
                leaves["moved"]+=1
                if x[0]==x[1]:leaves["same"]+=1
                counts[menu[x]]+=1
                move(i,state,x,j)
                if k==18:move(i,state,x,j+1)
        tokens=parse(trees[i])
        walk(tokens,start)
        assert not parts and next(tokens,None)is None
    assert set(counts)==set(menu.values()),(k,set(menu.values())-set(counts))
    print(k,'sites',k,'kept',leaves['kept'],'moved',leaves['moved'],'same-slope moves',leaves['same'],'total',sum(counts.values()),'schedules',len(menu))
    return Counter(kept=leaves["kept"],moved=leaves["moved"],same=leaves["same"],sites=k,schedules=len(menu))
if __name__=='__main__':
    root=Path(sys.argv[1])
    ordinary=json.loads(Path('routes.json').read_text())
    totals=sum((audit(root,k,ordinary) for k in range(18,33)),Counter())
    print('Totals',dict(totals))
