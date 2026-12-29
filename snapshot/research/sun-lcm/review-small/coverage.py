if not __debug__: raise RuntimeError("Enable Python assertions")
from collections import defaultdict
from math import lcm,gcd,prod,log
from bisect import bisect_right
import sys,glob
from pathlib import Path

def check(path):
    k=int(Path(path).stem)
    data=defaultdict(list)
    for r in open(path):
        D,a,b=map(int,r.split())
        assert 0<=a<b<=D and (not data[D] or data[D][-1][1]<a)
        data[D].append((a,b))
    entrances={d:[p[0]for p in ranges]for d,ranges in data.items()}
    density={d:sum(h-l for l,h in ranges)/d for d,ranges in data.items()}
    header='r21/k21.tsv' if k==21 else glob.glob('input/replay*/k%d.tsv'%k)[0]
    n,p,m=map(int,open(header).readline().split())
    assert n==k and all(p*m%d==0 for d in data)
    def lift(previous,mul,D):
        for t in range(mul):
            z=t*D
            for lo,hi in previous:yield lo+z,hi+z
    def gaps(previous,d):
        xs=entrances[d]
        seg=data[d]
        for lo,hi in previous:
            while lo<hi:
                pos=lo%d
                j=bisect_right(xs,pos)
                if j and seg[j-1][1]>pos:
                    lo+=seg[j-1][1]-pos
                else:
                    nxt=xs[j] if j<len(xs) else d+xs[0]
                    end=min(hi,lo+nxt-pos)
                    assert end>lo
                    yield lo,end
                    lo=end
    unc=[(0,1)]
    old=1
    left=set(data)
    while unc and left:
        def score(d):
            if old==1:return density[d],-d
            g=d//gcd(d,old)
            m=g*old
            return (sum(density[w]for w in left if m%w==0)/(1+log(g))**2.4,-g)
        d=max(left,key=score)
        target=lcm(old,d)
        stream=[(0,target)] if old==1 else lift(unc,target//old,old)
        for v in sorted(left,key=density.__getitem__,reverse=True):
            if target%v==0:
                stream=gaps(stream,v)
                left.remove(v)
        unc=list(stream)
        old=target
        print(k,'period',target,'unc',len(unc),'total',sum(b-a for a,b in unc),'strides remaining',len(left),flush=True)
    assert not unc
    print('Independent residue cover PASSED for k',k,'common period',p*m,'verified strides',len(data),flush=True)
for p in sys.argv[1:]:check(p)
