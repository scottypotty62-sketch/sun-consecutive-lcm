#!/usr/bin/env python3
"""Standalone Python verifier for a fixed-length interval-cover certificate.

The input contains only choices of integer parameters. No claimed interval,
number of residues, computed multipliers or external search code is needed.
"""
from math import factorial, gcd, lcm, prod
from functools import lru_cache
from pathlib import Path
from argparse import ArgumentParser
from time import process_time


def require(test, message):
    if not test:
        raise ValueError(message)


@lru_cache(None)
def primes(k):
    return [p for p in range(2,k+1) if all(p%d for d in range(2,p))]


def ord_p(n,p):
    require(n>0,'Expected positive valuation input')
    e=0
    while n%p==0:
        e+=1
        n//=p
    return e


@lru_cache(None)
def divisors(n,k):
    require(n>0,'Expected positive divisor input')
    values=[1]
    for p in primes(k):
        e=ord_p(n,p)
        values=values+[d*p**j for d in values for j in range(1,e+1)]
        n//=p**e
    require(n==1,'Prime outside the allowed set')
    return sorted(values)


def check_prefix(k,tail):
    F=factorial(k)
    powers=[p**ord_p(F,p) for p in primes(k)]
    require(prod(powers)==F,'Bad prime powers')
    available=k-len(powers)
    first=sum(powers)+available
    A=0
    digits=[]
    for _ in range(available):
        prev=1
        for d in divisors(F,k):
            require(F%d==0,'Nondivisor')
            if d>prev+A+1:
                break
            prev=d
        digits.append(prev)
        A+=prev-1
    require(first<=2**k-2 and first+A+1>=tail,'Insufficient initial interval')
    print('Powers',powers)
    print('Last divisors',digits)
    print('Minimum',first,'initial interval ends',first+A,'tail starts',tail)


def bounds(k,P,R):
    slots=[]
    for i in range(k):
        cap=prod(abs(j-i) for j in range(k) if j!=i)
        need=1
        for p in primes(k-1):
            H=p
            while H*p<=k:
                H*=p
            if (R+i)%gcd(P,H)==0:
                need*=p**ord_p(cap,p)
        slots.append((i,need,cap))
    return slots


worker=None


def moments(k,group,total):
    """All first moments at one fixed total of allowable increments."""
    require(total>=0,'Negative target sum')
    options=[]
    for i,step,minimum,cap in group:
        choices=[]
        # No large divisor tables are needed. Multiples of the baseline
        # correspond to increments spaced exactly minimum/step apart.
        require(minimum%step==0,'Invalid group minimum')
        for x in range(0,total+1,minimum//step):
            candidate=minimum+step*x
            if cap%candidate==0:
                choices.append(x)
        options.append((i,choices))
    options.sort(key=lambda e:len(e[1]))
    if worker is not None:
        print(len(options),total,file=worker.stdin)
        for i,values in options:
            print(i,len(values),*values,file=worker.stdin)
        worker.stdin.flush()
        return int(worker.stdout.readline(),16)
    # A preliminary subset-sum calculation only prunes impossible suffixes.
    endmask=(1<<(total+1))-1
    suffix=[1]*(len(options)+1)
    for j in reversed(range(len(options))):
        value=0
        for x in options[j][1]:
            value |= suffix[j+1]<<x
        suffix[j]=value&endmask
    states={0:1}
    for a,(i,values) in enumerate(options):
        allowed=tuple((suffix[a+1]>>(total-b))&1 for b in range(total+1))
        nextstates={}
        for b,bits in states.items():
            for x in values:
                c=b+x
                if c>total:
                    break
                if allowed[c]:
                    nextstates[c]=nextstates.get(c,0)|(bits<<(i*x))
        states=nextstates
    return states.get(total,0)


def ones(bits):
    for i,byte in enumerate(bits.to_bytes((bits.bit_length()+7)//8,'little')):
        while byte:
            lsb=byte&-byte
            yield 8*i+lsb.bit_length()-1
            byte-=lsb


def compress(a,b,q):
    """Each bit j certifies the whole block [q*j,q*j+q-1]."""
    residues=[0]*q
    for x in ones(a):
        residues[x%q]|=1<<(x//q)
    common=None
    for profile in sorted(set(residues),key=int.bit_count):
        m=0
        for u in ones(profile):
            m|=b<<u
        common=m if common is None else common&m
        if not common:
            break
    require(common,'No complete block in row')
    return common


def cover_row(k,P,period,row):
    R,a11,a13,q,Q,lowmask,midmask,t,y,h,count,*extras,S=row
    require(0<=count<=k and len(extras)==2*count,'Invalid extra requirements')
    pins=dict(zip(extras[::2],extras[1::2]))
    require(len(pins)==count and all(0<=i<k for i in pins),'Invalid extra positions')
    require(P>0 and q>0 and Q%q==0 and Q>0 and S>0 and period%(P*S)==0,'Invalid scales')
    require(lowmask>0 and midmask>=0 and not (lowmask&midmask)
            and lowmask+midmask<(1<<k)-1,'Invalid split')
    base=P
    masks={11:a11,13:a13}
    for p,mask in masks.items():
        require(0<=mask<(1<<p),'Invalid class subset')
        if mask:
            require(base%p==0 and (base//p)%p!=0 and k<p*p,'Invalid modulus')
            base//=p
    require(0<=R<base,'Invalid start')
    def allowed(r):
        return all(not m or (m>>((-r)%p))&1 for p,m in masks.items())
    starts=[r for r in range(R,P,base) if allowed(r)]
    require(starts,'Empty set of start classes')
    # A single menu must work simultaneously for all the listed start classes.
    slots=bounds(k,P,starts[0])
    for r in starts[1:]:
        for i,d,A in bounds(k,P,r):
            slots[i]=(i,lcm(slots[i][1],d),A)
    B=W=0
    low=[]
    mid=[]
    high=[]
    for i,d,A in slots:
        if lowmask>>i&1:
            step,group=1,low
        elif midmask>>i&1:
            step,group=q,mid
        else:
            step,group=Q,high
        if i in pins:
            require(pins[i]>0 and pins[i]%d==0 and A%pins[i]==0,'Invalid extra divisor')
            d=pins[i]
        m=lcm(step,d)
        require(A%m==0,'Invalid baseline')
        B+=m
        W+=i*m
        group.append((i,step,m,A))
    require(t>=0 and y>=0 and h>=0 and S==B+t+q*y+Q*h,'Bad sum split')
    a=moments(k,low,t)
    if mid:
        a=compress(a,moments(k,mid,y),q)
        ratio=Q//q
    else:
        require(Q==q and y==0,'Bad empty group')
        ratio=q
    common=compress(a,moments(k,high,h),ratio)
    lo=0
    hi=0
    intervals=[]
    for index in ones(common):
        if hi!=index:
            if lo<hi:
                intervals.append((lo,hi))
            lo=index
        hi=index+1
    intervals.append((lo,hi))
    for l,u in sorted(intervals,key=lambda v:v[1]-v[0],reverse=True)[:2]:
        T0=W+l*Q
        T1=W+u*Q-1
        require(0<T0<=T1<(k-1)*S,'Invalid first moment')
        stride=P*S
        for r in starts:
            for start in (r*S+T0,-r*S-T1):
                z=start%stride
                end=z+T1-T0
                require(end-z<stride,'Interval exceeds the period')
                yield z,min(end,stride-1)
                if end>=stride:
                    yield 0,end-stride


def input_lines(path):
    for index in range(5):
        p=path if index==0 else path.with_name(path.stem+'-%03d.tsv'%(index+1))
        with p.open() as f:
            yield from f


def verify(path):
    lines=input_lines(path)
    k,P,M=map(int,next(lines).split())
    period=P*M
    rows=[tuple(map(int,line.split())) for line in lines if line.strip()]
    require(k>=3 and P>0 and M>0 and rows,'Invalid header')
    check_prefix(k,(k-1)*max(row[-1] for row in rows))
    start=process_time()
    periods={}
    for i,row in enumerate(rows,1):
        require(row[0]>0 and row[-1]>0 and P%row[0]==0 and M%row[-1]==0, 'Invalid period')
        stride=row[0]*row[-1]
        periods.setdefault(stride,[]).extend(cover_row(k,row[0],stride,row[1:]))
        require(period%stride==0,'Incompatible stride')
        if i%50==0 or i==len(rows):
            print('Rows',i,'CPU',round(process_time()-start,2),flush=True)
    import bisect
    for stride,intervals in periods.items():
        merged=[]
        for a,b in sorted(intervals):
            require(0<=a<=b<stride,'Bad interval')
            if not merged or merged[-1][1]+1<a:
                merged.append([a,b])
            else:
                merged[-1][1]=max(merged[-1][1],b)
        periods[stride]=merged
    def remainder(gaps,D,covered):
        ends=[b for a,b in covered]
        for a,b in gaps:
            # The gaps and covered intervals are inclusive at both endpoints.
            for offset in range((a//D)*D,b+1,D):
                left=max(a-offset,0)
                right=min(b-offset,D-1)
                i=bisect.bisect_left(ends,left)
                while i<len(covered) and covered[i][0]<=right:
                    if left<covered[i][0]:
                        yield left+offset,covered[i][0]+offset-1
                    left=covered[i][1]+1
                    i+=1
                if left<=right:
                    yield left+offset,right+offset

    def lift(gaps,base,nextbase):
        for delta in range(0,nextbase,base):
            for a,b in gaps:
                yield a+delta,b+delta

    levels=[1026141177600, 2052282355200, 6156847065600, 18470541196800, 55411623590400, 277058117952000, 1385290589760000, 23549940025920000, 730048140803520000]
    require(levels[-1]==period,'Final level differs from slope multiple')
    gaps=[(0,levels[0]-1)]
    base=levels[0]
    for m in levels:
        target=m
        require(target>0 and target%base==0,'Invalid period lift')
        stream=lift(gaps,base,target)
        strides=[v for v in periods if target%v==0]
        strides.sort(key=lambda v:-sum(b-a+1 for a,b in periods[v])*(period//v))
        for D in strides:
            stream=remainder(stream,D,periods.pop(D))
        gaps=list(stream)
        base=target
        print('Period',base,'uncovered intervals',len(gaps),'CPU',round(process_time()-start,2),flush=True)
    require(not gaps,('Uncovered residue',gaps[:1]))
    print('All',period,'residues covered for k =',k,'using',len(rows),'rows')


if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('file',type=Path)
    parser.add_argument('--fast',action='store_true',help='Use the optional local GMP helper')
    args=parser.parse_args()
    if args.fast:
        import subprocess
        program=Path(__file__).resolve().with_name('moments')
        worker=subprocess.Popen([str(program)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
    try:
        verify(args.file)
    finally:
        if worker is not None:
            worker.stdin.close()
            require(worker.wait()==0,'The optional helper failed')
