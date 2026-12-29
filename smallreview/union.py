"""Exact modular covering checker. Integer intervals are half open."""
import sys,time
from collections import defaultdict
from math import lcm,factorial
from pathlib import Path
from bisect import bisect_right
from fractions import Fraction

def check(x,n):
    if not x:raise ArithmeticError(n)

# k, input row count, common modulus, maximum slope, number of distinct slopes.
TEST={
    14:(172,5443200000,6480000,6),
    15:(521,25401600000,30240000,39),
    16:(1402,522547200000,207360000,40),
    17:(2825,8230118400000,1632960000,91),
    18:(1240,73766246400000,14636160000,91),
    19:(3781,7302858393600000,131725440000,240),
    20:(17784,73007837179200000,1316880180000,195),
    21:(60526,730048140803520000,13168256508000,435),
    22:(8525,8030501557182720000,144850316688000,179),
}

def join(intervals):
    out=[]
    for l,r in sorted(intervals):
        if not out or out[-1][1]<l:out.append((l,r))
        elif out[-1][1]<r:out[-1]=(out[-1][0],r)
    return out

def put(dest,d,l,r):
    length=r-l
    check(0<length<=d,('nonpositive run',l,r,d))
    a=l%d
    if a+length<=d:dest.append((a,a+length))
    else:dest.extend(((a,d),(0,a+length-d)))

def read(k,filename,top=12,allow_empty=False):
    rows=0
    slopes=set()
    intervals=defaultdict(list)
    with open(filename) as f:
        for line in f:
            n,p,s,num,*t=map(int,line.split())
            check(n==rows+1 and p>0 and 0<s<=factorial(k-1) and num>=1 and len(t)>=num+(0 if allow_empty else 2) and (len(t)-num)%2==0,('row fields',n))
            rows=n
            slopes.add(s)
            stride=p*s
            roots=t[:num];ends=t[num:]
            check(all(0<=r<p for r in roots),'start range')
            intervals.setdefault(stride,[])
            runs=list(zip(ends[::2],ends[1::2]))
            runs.sort(key=lambda lr:(lr[0]-lr[1],lr[0]))
            for x,y in runs[:top]:
                check(0<=x<y<=(k-1)*s,('illegal moment',n,x,y))
                for r in roots:
                    a,b=x+s*r,y+s*r
                    put(intervals[stride],stride,a,b)
                    put(intervals[stride],stride,1-b,1-a)
    check((rows,lcm(*intervals),max(slopes),len(slopes))==TEST[k],('table facts',k,rows,len(slopes),len(intervals)))
    for d,t in intervals.items():intervals[d]=join(t)
    return intervals

def total(intervals):return sum(b-a for a,b in intervals)

# At every subtraction we cross-check the deleted cardinality via a
# separate prefix measure of the covered arcs.
def subtract(a,d,stripes,check_steps=True):
    if not stripes:return a
    starts,ends=zip(*stripes)
    out=[]
    before=[0]
    for l,r in stripes:
        before.append(before[-1]+r-l)
    def integral(v):
        t,x=divmod(v,d)
        j=bisect_right(starts,x)
        result=t*before[-1]+before[j]
        if j and ends[j-1]>x:result-=ends[j-1]-x
        return result
    should=0
    size=len(stripes)
    for u,v in a:
        if check_steps:should+=v-u-integral(v)+integral(u)
        offset=u-u%d
        j=bisect_right(ends,u-offset)
        while u<v:
            if j==size:
                j=0
                offset+=d
            y=min(v,offset+starts[j])
            if y>u:out.append((u,y))
            u=offset+ends[j];j+=1
    if check_steps:
        check(total(out)==should,('cardinality',should,total(out)))
        prev=0
        for l,r in out:
            check(prev<=l<r and integral(l)==integral(r),('illegal remainder',l,r))
            prev=r
    return out

def cover(m,intervals,verbose=True,mode=0,check_steps=True):
    check(lcm(*intervals)==m,'wrong period')
    d=1
    undef=[(0,1)]
    pending=set(intervals)
    dens={p:Fraction(total(arcs),p) for p,arcs in intervals.items()}
    chain=[]
    while pending and undef:
        if isinstance(mode,tuple):
            check(len(mode)>len(chain),'short supplied period chain')
            zd=mode[len(chain)]
        elif d==1:
            zd=max(pending,key=lambda p:(dens[p],-p))
        elif mode==1:zd=lcm(d,min(pending))
        else:
            choices={lcm(d,p) for p in pending}
            def score(z):
                return sum(dens[p] for p in pending if z%p==0)**2/(z//d), -z
            zd=max(choices,key=score)
        multiple=zd//d
        check(zd>0 and multiple*d==zd and m%zd==0,'invalid lift')
        if d==1:undef=[(0,zd)]
        else:
            check(len(undef)*multiple<5000000,('large lift',d,zd,len(undef)))
            undef=[(l+j,r+j) for j in range(0,zd,d) for l,r in undef]
        d=zd
        ready=sorted([p for p in pending if d%p==0],key=lambda p:(-dens[p],p))
        check(ready,'no new row')
        for p in ready:
            undef=subtract(undef,p,intervals[p],check_steps)
            pending.remove(p)
            if not undef:break
        chain.append((d,len(undef),total(undef)))
        if verbose:print('period',d,'remaining intervals',len(undef),'remaining residues',total(undef),'pending strides',len(pending),flush=True)
    return undef,chain

def main():
    k=int(sys.argv[1]);start=time.process_time()
    top=int(sys.argv[2]) if len(sys.argv)>2 else 12
    mode=int(sys.argv[3]) if len(sys.argv)>3 else 0
    name=sys.argv[4] if len(sys.argv)>4 else f'tmp/r{k}'
    I=read(k,name,top)
    print('k',k,'top',top,'merged runs',sum(map(len,I.values())),'strides',len(I),'period',TEST[k][1],'cpu',time.process_time()-start,flush=True)
    u,chain=cover(TEST[k][1],I,mode=mode)
    print('uncovered',total(u),'examples',u[:4],'cpu',time.process_time()-start,flush=True)
    if not u:
        Path('tmp').mkdir(exist_ok=True)
        with open(f'tmp/union{k}-{top}.txt','w') as f:
            for d,x in sorted(I.items()):
                for a,b in x:print(d,a,b,file=f)
        print('PASS',k,'using up to',top,'runs per row',flush=True)
    else:sys.exit(1)
if __name__=='__main__':main()
