"""Check length 13 support and reconstruct the low coefficient tuples."""
from math import factorial as fact,gcd
from collections import defaultdict,Counter
from functools import lru_cache
from time import process_time
from pathlib import Path
import sys
T=81259200
P0=360
A=18
M=T//A
INV=pow(7,-1,T)
Cap=tuple(fact(i)*fact(12-i) for i in range(13))
def ppart(n,p):
    u=1
    while n%p==0:n//=p;u*=p
    return u
@lru_cache(None)
def need(p,r):
    a=[1]*13
    for g,H in zip((2,3,5,7,11),(8,9,5,7,11)):
        for i,c in enumerate(Cap):
            if (r+i)%gcd(p,H)==0:a[i]*=ppart(c,g)
    return tuple(a)
def bits(n):
    while n:
        bit=n&-n
        yield bit.bit_length()-1
        n-=bit
def pack(vs):
    n=0
    for x in vs:n|=1<<x
    return n
def menu(d,i,b,q,m):
    return [x for x in range(m+1) if (b+q*x)%d[i]==0 and Cap[i]%(b+q*x)==0]
def low_traces(d,sites,t,X):
    opts=[(i,b,menu(d,i,b,7,t)) for i,b in sites]
    order=sorted(opts,key=lambda v:len(v[2]))
    order=order[::2]+order[1::2][::-1]
    ok=[1];mask=(1<<(t+1))-1
    for _,_,choices in reversed(order):
        out=0
        for a in choices:out|=ok[-1]<<a
        ok.append(out&mask)
    ok.reverse()
    history=[{0:1}]
    for j,(i,b,opts) in enumerate(order):
        curr={};prev=history[-1];use=set(t-n for n in bits(ok[j+1]))
        if len(use)<len(prev):
            for n in use:
                word=0
                for a in opts:
                    if a>n:break
                    word|=prev.get(n-a,0)<<(i*a)
                if word:curr[n]=word
        else:
            for c,w in prev.items():
                for a in opts:
                    if c+a>t:break
                    if c+a in use:curr[c+a]=curr.get(c+a,0)|(w<<(i*a))
        history.append(curr)
    for x in X:
        assert history[-1][t]>>x&1
        n,y=t,x
        vals=[]
        for j in reversed(range(len(order))):
            i,b,opts=order[j]
            for a in opts:
                u,v=n-a,y-i*a
                if u>=0 and v>=0 and (history[j].get(u,0)>>v)&1:
                    vals.append((i,b+7*a));n=u;y=v;break
            else:raise ValueError('no witness')
        assert n==y==0
        yield tuple(sorted(vals))
def read(path,reconstruct):
    groups=defaultdict(lambda: defaultdict(list))
    words={}
    n=0
    for line in Path(path).read_text().splitlines():
        p,r,s,q,m,t,h,*v=map(int,line.split())
        b=v[:13];k=v[13];X=v[14:14+k];Y=v[15+k:]
        assert v[14+k]==len(Y) and 1<=k and Y and max(Y)<=12*h
        assert q%A==0 and 0<=r<p and T%(p*s)==0 and s<=Cap[0]
        assert sum(b)+7*(t+q*h)==s
        lo=tuple((i,c) for i,c in enumerate(b) if m>>i&1)
        hi=tuple((i,c) for i,c in enumerate(b) if (m>>i&1)==0)
        d=need(p,r)
        assert all(c>0 and c%d[i]==0 and Cap[i]%c==0 for i,c in enumerate(b))
        key=(p,r,q,hi)
        z=pack(Y)
        words[key,h]=words.get((key,h),0)|z
        w=sum(i*c for i,c in enumerate(b))
        traces=low_traces(d,lo,t,X) if reconstruct else [()]*k
        for fixed,x in zip(traces,X):
            if reconstruct:
                assert sum(c for i,c in fixed+hi)+7*q*h==s
                assert sum(i*c for i,c in fixed+hi)==w+7*x
            pos=((s*r+w+7*x)*INV)%(s*p)
            groups[key][h].append((fixed,pos,s))
            n+=1
    return dict(groups),words
def metrics(gr,words,replay=False):
    peak=[]
    counts=Counter()
    total=0
    for key,slices in gr.items():
        p,r,q,hi=key
        H=max(slices)
        d=need(p,r)
        menus=[(i,b,menu(d,i,b,7*q,H)) for i,b in hi]
        n=sum(len(opt) for _,_,opt in menus)
        pitch=12*H+1
        size=pitch*(H+1)
        total+=size*n
        peak.append((size*n,H,n,q,p,r))
        counts[q]+=1
        if replay:
            clip=(1<<size)-1
            X=1
            for i,b,opts in sorted(menus,key=lambda z:len(z[2])):
                V=0
                for x in opts:V|=X<<((pitch+i)*x)
                X=V&clip
            for h in slices:
                w=words[key,h]
                assert w & (X>>(h*pitch)) == w
    print('high grids',len(gr),'slices',len(words),'qcounts',counts)
    print('raw shift volume GB',round(total/8e9,2),'worst MB,H,menus,q,p,r',[(round(a/8e6,2),*b) for a,*b in sorted(peak,reverse=True)[:8]])
def coverage(gr,words):
    cols=[0]*A
    entries=replicas=0
    hist=Counter()
    mask=(1<<M)-1
    for key,slices in gr.items():
        p,r,q,hi=key
        for h,shifts in slices.items():
            Y=list(bits(words[key,h]))
            Z=pack(y*(q//A) for y in Y)
            rev=pack((12*h-y)*(q//A) for y in Y)
            for fixed,pos,s in shifts:
                entries+=1
                for k in range(pos,T,p*s):
                    m,a=divmod(k,A)
                    cols[a]|=Z<<m
                    b,c=divmod((-k-q*(12*h))%T,A)
                    cols[c]|=rev<<b
                    replicas+=1;hist[a]+=1;hist[c]+=1
    holes=[]
    for a,val in enumerate(cols):
        misses=mask&~(val|(val>>M))
        holes.append(misses.bit_count())
    print('low tuples',entries,'one-sided replicas',replicas,'marks/channel',hist)
    print('gaps',sum(holes),holes)
    assert not sum(holes)
if __name__=='__main__':
    assert __debug__
    t=process_time();proof='--full' in sys.argv
    gr,w=read(sys.argv[1],proof)
    print('read',round(process_time()-t,3),flush=True)
    metrics(gr,w,proof)
    print('checked',round(process_time()-t,3),flush=True)
    coverage(gr,w)
    print('PASS',round(process_time()-t,3))
