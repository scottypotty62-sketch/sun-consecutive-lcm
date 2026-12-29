"""Generate a compact interval certificate for dyadic divisor profiles."""
from pathlib import Path
from bisect import bisect_right
from collections import Counter
from enumerate import common,fac
import time,sys

def make_divisors(F):
    out=[1]
    for p,e in fac(F).items():
        old=out
        out=[d*p**j for j in range(e+1) for d in old]
    out.sort()
    return out

def gather(k):
    F=common(k)
    pp={j:v for line in open('required.tsv') for f,j,v in [tuple(map(int,line.split()))] if f==F}
    assert pp and all(0<v<=1<<24 for v in pp.values())
    D=make_divisors(F)
    return F,pp,D

def compress(F,pp,D,W=8):
    # Global angular scale. Each sector has width 2^(H-W).
    jmin=min(pp)
    jmax=max(pp)
    H=max(W,jmax)
    unit=1<<H
    stride=1<<(H-W)
    e=(F&-F).bit_length()-1
    stat=Counter()
    def node(left,right,a,d):
        tag=1
        ln=left.bit_length()
        assert ln<65536
        head=tag+(ln<<2)
        shift=18
        if d is not None:
            assert d.bit_length()<=a+2
            head+=2+(d<<shift)
            shift+=a+2
            stat['anchors']+=1
        else:
            stat['vertical']+=1
        return head+(left<<shift)+(right<<(shift+ln))

    def work(a,b,goals):
        X=max(pp.get(j,1) for j in range(a,b+1))
        span=b-a
        pts=[]
        if span<=e:
            cut=bisect_right(D,1<<a)
            i=cut-1
            while i>=0 and (D[i]>>(e-span+1))<<(e-span+1)==D[i]:i-=1
            if i>=0:pts.append(D[i]<<(H-a))
            top=bisect_right(D,2<<a)
            mask=(1<<(e-span+1))-1
            pts.extend(x<<(H-a) for x in D[cut:top] if x&mask)
        below=[]; comb=[]
        for lower,upper,u,v in goals:
            anchors=[]; holes=[]
            end=v or upper
            while True:
                far=max(lower,(X+1)*u//X)
                if end<=far:
                    holes.append(None)
                    break
                t=bisect_right(pts,far)
                if t and u<pts[t-1]:
                    m=pts[t-1]
                    assert u<m<end
                    anchors.append(m>>(H-a))
                    holes.append(None)
                    u=m
                else:
                    m=pts[t] if t<len(pts) and pts[t]<end else v
                    assert a<b,('uncovered',a,b,X,lower,upper,u,v,m)
                    holes.append(len(below))
                    below.append((lower,upper,u,m))
                    if m==v:break
                    anchors.append(m>>(H-a))
                    u=m
            assert len(anchors)+1==len(holes)
            comb.append((anchors,holes))
        del pts
        sub=[]
        if below:
            mid=(a+b)//2
            left=work(a,mid,below)
            right=work(mid+1,b,below)
            sub=[node(l,r,a,None)for l,r in zip(left,right)]
        values=[]
        for anchors,holes in comb:
            def chain(i,j):
                if i==j:return 0 if holes[i] is None else sub[holes[i]]
                t=(i+j)//2
                return node(chain(i,t),chain(t+1,j),a,anchors[t])
            values.append(chain(0,len(anchors)))
        return values
    goals=[(unit+i*stride,unit+(i+1)*stride,0,0)for i in range(1<<W)]
    out=work(jmin,jmax,goals)
    stat.update(bits=sum(v.bit_length()for v in out),maxBits=max(v.bit_length()for v in out))
    header=(F,H,W,jmin,jmax,sum((x-1)<<(24*j)for j,x in pp.items()))
    return header,out,stat

def output(k):
    t=time.monotonic()
    F,pp,D=gather(k)
    h,v,s=compress(F,pp,D)
    print(k,s,'time',round(time.monotonic()-t,1),flush=True)
    with open(f'profile{k}.code','w')as fh:
        print(*h[:-1],hex(h[-1]),file=fh)
        for i,x in enumerate(v):print(i,hex(x),file=fh)
if __name__=='__main__':output(int(sys.argv[1]))
