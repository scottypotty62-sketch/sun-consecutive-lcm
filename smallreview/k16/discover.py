"""Length 16 arithmetic search and rendering, Python >= 3.10.

Call with the source TSV followed by an output directory. The input file
needed16.json selects the short interval list, in the exact order required
by SunBands16. All supplied data are checked by the Lean kernel separately.
"""
from functools import lru_cache
from math import factorial, gcd, lcm, prod
from pathlib import Path
import sys, time, json, gzip

def ppart(v, p):
    out=1
    while v%p==0:
        out*=p
        v//=p
    return out

def setbits(x):
    while x:
        low=x & -x
        yield low.bit_length()-1
        x-=low

@lru_cache(None)
def divisors(n):
    a=[1]
    for p in [2,3,5,7,11,13]:
        b=a[:]
        m=1
        while n%p==0:
            m*=p
            n//=p
            a.extend(x*m for x in b)
    assert n==1
    return sorted(a)

def rows(source, wanted):
    cap=[factorial(i)*factorial(15-i) for i in range(16)]
    data=Path(source).read_text().splitlines()
    assert list(map(int,data[0].split()))==[16,2520,207360000]
    seen=set()
    for j,line in enumerate(data[1:],1):
        if j not in wanted:
            continue
        R,q,mask,a,S=map(int,line.split())
        assert 0<=R<2520 and q>0 and S<=factorial(15) and 522547200000%(2520*S)==0
        force=[prod(ppart(c,p) for p,H in [(2,16),(3,9),(5,5),(7,7),(11,11),(13,13)]
                    if (R+i)%gcd(2520,H)==0) for i,c in enumerate(cap)]
        base=[lcm(b, 1 if mask>>i&1 else q) for i,b in enumerate(force)]
        assert all(c%b==0 for c,b in zip(cap,base))
        W=sum(i*b for i,b in enumerate(base))
        t=(S-sum(base))%q+a*q
        h=(S-sum(base)-t)//q
        assert 0<=t<4096 and 0<=h<4096 and sum(base)+t+q*h==S
        target=0
        for u,v in wanted[j]:
            assert W<=u<v and (u-W)%q==(v-W)%q==0
            target|=((1<<((v-u)//q))-1)<<((u-W)//q)
        assert target
        seen.add(j)
        yield j,R,S,q,mask,t,h,cap,base,target
    assert seen==wanted.keys()

def fiber(cap,base,mask,low,step,m):
    """Boolean DP in total and moment with suffix-feasibility pruning."""
    o={}
    for i,(c,b) in enumerate(zip(cap,base)):
        if bool(mask>>i&1)!=low:
            continue
        assert b%step==0
        xs=[(x-1)*b//step for x in divisors(c//b) if (x-1)*b<=m*step]
        if len(xs)>1:
            o[i]=xs
    order=sorted(o,key=lambda i:-len(o[i]))
    order=order[1::2]+order[::2][::-1]
    clip=(1<<(m+1))-1
    suffix=[1]
    for i in reversed(order):
        v=0
        for x in o[i]:
            v|=suffix[-1]<<x
        suffix.append(v&clip)
    suffix.reverse()
    pre=[{0:1}]
    for a,i in enumerate(order):
        z={}
        keep=set(m-x for x in setbits(suffix[a+1]))
        for t,w in pre[-1].items():
            for x in o[i]:
                u=t+x
                if u>m:
                    break
                if u in keep:
                    z[u]=z.get(u,0)|(w<<(i*x))
        pre.append(z)
    target=yield pre[-1][m]
    assert target and target&pre[-1][m]==target
    lo=(target&-target).bit_length()-1
    bits=target>>lo
    n=bits.bit_length()
    d=(n-1).bit_length()
    # Trace all demanded moments together. The keys encode the remaining
    # mass and the moment already assigned. The value records target lanes.
    path={(m,0):bits}
    sites=[]
    for idx in reversed(range(len(order))):
        i=order[idx]
        masks={x:0 for x in o[i]}
        nxt={}
        for (t,y),v in path.items():
            for x in o[i]:
                if x>t:
                    break
                pref=pre[idx].get(t-x)
                if not pref:
                    continue
                delta=y+i*x-lo
                z=v & (pref << delta if delta>=0 else pref >> (-delta))
                if not z:
                    continue
                masks[x]|=z
                loc=t-x,y+i*x
                nxt[loc]=nxt.get(loc,0)|z
                v^=z
                if not v:
                    break
            assert not v
        path=nxt
        xs=[x for x in o[i] if masks[x] and x]
        cols=[0]*len(xs).bit_length()
        for j,x in enumerate(xs,1):
            for l in range(len(cols)):
                if (j>>l)&1:
                    cols[l]|=masks[x]
        if cols:
            sites.append((i,[0]+xs,cols[::-1]))
    assert all(t==0 and w==(1<<(y-lo)) for (t,y),w in path.items())
    yield (m,lo,n,d,bits,sites)

def panels(A,H,q,target):
    """Choose a common translation set for a group of remainders."""
    mask=(1<<q)-1
    low=[]
    while A:
        low.append(A&mask)
        A>>=q
    remainders=mask
    groups={}
    while remainders:
        i=(remainders&-remainders).bit_length()-1
        allowed=[j for j,bits in enumerate(low) if bits>>i&1]
        avail=remainders
        need=target
        sel=[]
        while need:
            j=max(allowed,key=lambda j:((need&(H<<j)).bit_count(),(avail&low[j]).bit_count(),-j))
            assert need&(H<<j)
            avail&=low[j]
            need&=~(H<<j)
            sel.append(j)
        assert avail>>i&1
        remainders^=avail
        key=tuple(sorted(sel))
        assert key not in groups
        groups[key]=avail
    w=0
    z=0
    for sel,avail in sorted(groups.items(),key=lambda e:(len(e[0]),e[0])):
        need=target
        for j in sel:
            w|=avail<<(j*q)
            need &= ~(z<<j)
        for j in sel:
            x=need&(H<<j)
            z |= x>>j
            need ^= x
        assert not need
    return groups,w,z

def fmt(g):
    t,lo,n,d,bits,sites=g
    def site(s):
        return '⟨'+str(s[0])+','+str(s[1])+',['+','.join(map(hex,s[2]))+']⟩'
    return f'⟨{t},{lo},{n},{d},{hex(bits)},['+','.join(map(site,sites))+']⟩'

def packet(r,pairs):
    j,R,S,q,mask,t,h,C,B,target=r
    a=fiber(C,B,mask,True,1,t)
    b=fiber(C,B,mask,False,q,h)
    A=next(a)
    H=next(b)
    groups,w,z=panels(A,H,q,target)
    g=a.send(w)
    v=b.send(z)
    ps=','.join(f'({hex(m)},{list(s)})' for s,m in groups.items())
    pairs=list(map(tuple,pairs))
    src=f'''noncomputable def packet{j} : Packet := ⟨{R},{S},{q},{B},
  {fmt(g)},
  {fmt(v)},
  {hex(target)},[{ps}],{pairs}⟩
theorem check{j} : packet{j}.ok = true := by decide +kernel
'''
    return src,(len(groups),w.bit_count(),g[2],z.bit_count(),v[2])

def main(source,out):
    t0=time.time()
    wanted={int(k):v for k,v in json.loads(Path(__file__).with_name('needed16.json').read_text()).items()}
    out=Path(out)
    out.mkdir(parents=True,exist_ok=True)
    for r in rows(source,wanted):
        j=r[0]
        p=out/f'row{j}.gz'
        if p.exists():
            continue
        src,stats=packet(r,wanted[j])
        raw=src.encode()
        zipped=gzip.compress(raw,compresslevel=2,mtime=0)
        p.with_suffix('.tmp').write_bytes(zipped)
        p.with_suffix('.tmp').rename(p)
        print(j,len(raw),len(zipped),*stats,round(time.time()-t0,2),flush=True)

if __name__=='__main__':
    main(*sys.argv[1:])
