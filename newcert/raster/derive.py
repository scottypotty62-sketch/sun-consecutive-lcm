"""Recreate the kernel input data from the article and the independent short cover.
Run from the root of the package, under Python 3.11 or newer.
"""
import sys,json,time,gzip
from pathlib import Path
from math import gcd,lcm
sys.path.insert(0,'snapshot/research/sun-lcm/small/replay14-15')
from verify import bounds,divisors,moments,ones
def lists(k=14):
 data=Path(f'snapshot/research/sun-lcm/small/replay14-15/k{k}.tsv').read_text().splitlines()
 k,P,M=map(int,data[0].split())
 for line in data[1:]:
    R,q,mask,j,S=map(int,line.split())
    B=W=0
    low=[]
    high=[]
    for i,d,A in bounds(k,P,R):
        small=(mask>>i)&1
        step=1 if small else q
        m=lcm(step,d)
        B+=m
        W+=i*m
        (low if small else high).append((i,step,m,A))
    t=(S-B)%q+j*q
    h=(S-B-t)//q
    yield R,P,M,S,q,mask,B,W,t,h,low,high
def calc(k,group,t):
    return [(i,m,[(m//b)*(x-1) for x in divisors(A//m,k) if (m//b)*(x-1)<=t]) for i,b,m,A in group]
def combine(x,w,t):
 out=0
 for a in w:out|=x<<a
 return out&((2<<t)-1)
def select(options,need):
    kept=[]
    while need:
        best=max(options,key=lambda i:((need&options[i]).bit_count(),-i))
        assert need&options[best]
        need &= ~options[best]
        kept.append(best)
    return sorted(kept)
def witness(opts,t,target):
    # leave greatest menu to be peeled separately
    active=sorted(opts,key=lambda i:len(opts[i]),reverse=True)
    for i in active[1:]+active[:1]:
      if len(opts[i])==1:continue
      choices=sorted([(j,opts[j]) for j in opts],key=lambda p:len(p[1]) if p[0]!=i else float('inf'))
      N=len(choices)
      suffix=[1]*(N+1)
      for j in reversed(range(N)):
        suffix[j]=combine(suffix[j+1],choices[j][1],t)
      states={0:1}
      for j,(idx,vals) in enumerate(choices[:-1]):
        nxt={}
        allowed=tuple((suffix[j+1]>>(t-b))&1 for b in range(t+1))
        for b,bits in states.items():
            for x in vals:
                c=b+x
                if c>t:break
                if allowed[c]:nxt[c]=nxt.get(c,0)|(bits<<(idx*x))
        states=nxt
      p={x:(states.get(t-x,0)<<(i*x)) for x in opts[i]}
      opts[i]=select(p,target)
    return opts
def simplify(k,group,t,target):
    opts={i:v for i,m,v in calc(k,group,t)}
    ini=sum(map(len,opts.values()))
    witness(opts,t,target)
    off={i:v[0] for i,v in opts.items()}
    t0=t-sum(off.values())
    rel=sum(i*x for i,x in off.items())
    active=[i for i,v in opts.items() if len(v)>1]
    if not active:
        assert t0==0 and target==1<<rel and off
        return dict(initial=ini,final=1,cost=0,offset=off,l=min(off),d=1,t=0,width=0,bits='0x1',slots=[(0,[0])])
    l=min(active);u=max(active)
    scale=gcd(*(z-v[0] for i,v in opts.items() for z in v))
    shift=rel+l*t0
    assert t0%scale==0 and all((y-shift)%scale==0 and y>=shift for y in ones(target))
    target0=sum(1<<((y-shift)//scale) for y in ones(target))
    t=t0//scale
    slots=[(i-l,[(z-v[0])//scale for z in v]) for i,v in opts.items() if len(v)>1]
    slots.sort(key=lambda r:len(r[1]))
    if len(slots)>1:slots=slots[-1:]+slots[:-2]+slots[-2:-1]
    n=sum(len(v) for i,v in slots)
    cost=(n-len(slots[0][1]))*t*t*(u-l)
    return dict(initial=ini,final=n,cost=cost,offset=off,l=l,d=scale,t=t,width=u-l,bits=hex(target0),slots=slots)
def prune(k,d,r):
    R,P,M,S,q,mask,B,W,t,h,lo,hi=r
    idx,P2,S2,n,R2,*rest=d
    assert P==P2 and S==S2 and n==1 and R==R2
    if not rest:return
    blocks=[]
    for a,b in sorted(zip(rest[::2],rest[1::2])):
        assert (a-W)%q==(b-W)%q==0 and a>=W
        blocks.append(((a-W)//q,(b-W)//q))
    target=sum(((1<<(b-a))-1)<<a for a,b in blocks)
    A=moments(k,lo,t);H=moments(k,hi,h)
    residues=[{} for _ in range(q)]
    for a in ones(A):residues[a%q][a//q]=H<<(a//q)
    keep=[select(o,target) for o in residues]
    a=sum(1<<(j*q+i) for i,xs in enumerate(keep) for j in xs)
    # restrict H by exactly the necessary positions (profile by profile)
    b=0
    for xs in sorted(set(map(tuple,keep)),key=len):
       need=target
       for j in xs:need&=~(b<<j)
       for j in xs:
           more=need&(H<<j)
           need^=more
           b|=more>>j
       assert not need
    U=simplify(k,lo,t,a);V=simplify(k,hi,h,b)
    if k==15 and V['d']>1:
        d=V['d']
        V['cost']*=d*d
        V['slots']=[(i,[v*d for v in vs])for i,vs in V['slots']]
        V['t']*=d
        V['bits']=hex(sum(1<<(i*d) for i in ones(int(V['bits'],16))))
        V['d']=1
    return dict(k=k,id=idx,r=R,p=P,s=S,q=q,mask=mask,blocks=blocks,left=U,right=V)

def main(k):
    start=time.time()
    ds=Path(__file__).parent
    computed=[]
    for r,line in zip(lists(k),open(ds/f'short{k}'),strict=True):
        out=prune(k,list(map(int,line.split())),r)
        if out:
            computed.append(out)
            if len(computed)%20==0:print(k,len(computed),round(time.time()-start,2),flush=True)
    data=json.load(gzip.open(ds/f'k{k}.json.gz'))
    assert data==json.loads(json.dumps(computed))
    print('PASS',len(data),'rows')
if __name__=='__main__':main(14)
