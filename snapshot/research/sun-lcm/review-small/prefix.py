if not __debug__: raise RuntimeError("Enable Python assertions")
# Independent prefix and slope checksum audit.
from math import factorial,lcm,prod
from glob import glob
from pathlib import Path

def factor(F):
    p=2
    while p<=F:
        e=0
        while F%p==0:
            e+=1
            F//=p
        if e: yield p,e
        p+=1
    
def verify(k,expected=None):
    F=factorial(k)
    decomp=list(factor(F))
    q=[p**e for p,e in decomp]
    assert prod(q)==F
    fixed=k+sum(a-1 for a in q)
    extra=k-len(q)
    assert fixed<=2**k-2
    A=0
    ds=[1]
    for p,e in decomp:
        ds=[a*p**j for a in ds for j in range(e+1)]
    ds=sorted(set(ds))
    assert ds[0]==1 and ds[-1]==F and all(F%d==0 for d in ds)
    # For each new digit allow the full divisor menu. Keep only the
    # contiguous component of its Minkowski sum starting at zero.
    growth=[]
    for _ in range(extra):
        last=0
        for d in ds:
            if d-1>last+1:break
            last=max(last,d-1+A)
        A=last
        growth.append(A)
    if k<14:
        s={10:[7560],11:[32400],12:[360000,270000,216000,180000,135000],13:sorted({int(r.split()[0])for r in open('input/replay13/plan.tsv') if r.strip()})}[k]
        m=lcm(*s)
        p=60 if k<12 else 120
        n=-1
    else:
        paths=glob('input/replay*/k%d.tsv'%k) if k!=21 else ['r21/k21.tsv']+sorted(glob('r21/k21-0*.tsv'))
        f=[r.split()for name in paths for r in open(name) if r.strip()]
        h,p,m=map(int,f.pop(0))
        assert h==k
        s={int(r[-1])for r in f}
        assert m==lcm(*s)
        assert k<19 or p==lcm(*(int(r[0])for r in f))
        n=len(f)
    tail=(k-1)*max(s)
    assert fixed+A+1>=tail
    lam=lcm(*range(1,k))
    rec=(k,fixed,factorial(k-1),lam,p,m,max(s),len(s),p*m)
    if expected: assert rec==expected,(rec,expected)
    print(*rec,'rows',n,'prefix_max',fixed+A,'tail_min',tail,'first',next(j for j,a in enumerate(growth,1)if fixed+a+1>=tail))

expected={int(r.split()[0]):tuple(map(int,r.split()))for r in list(open('input/parameters.tsv'))[1:]}
for k in range(10,23):
    verify(k,expected.get(k))
