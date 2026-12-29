"""Independent arithmetic spot checks, tracing selected rows through to LCM tuples.

Invoke after run_rows.sh. No test depends on any verification program in the
manuscript project. Python integers give an alternative to packed-word C++.
"""
from math import factorial,gcd,lcm,prod
from pathlib import Path
from collections import Counter
from random import Random
import sys,time
from union import TEST,check
def inputs(top,k):
    small=top/'small'
    data=next(small.glob(f'replay*/k{k}.tsv'))
    cert=[]
    with data.open() as f:
        K,P,C=map(int,next(f).split())
        check(K==k and P*C==TEST[k][1],'file header')
        cert.extend(tuple(map(int,z.split())) for z in f if z.strip())
    for other in sorted(data.parent.glob(data.stem+'-*.tsv')):
        cert.extend(tuple(map(int,z.split())) for z in other.read_text().splitlines() if z.strip())
    check(len(cert)==TEST[k][0],'input rows')
    return P,C,cert

def ppart(n,p):
    v=1
    while n%p==0:v*=p;n//=p
    return v

def details(k,P,row):
    if k<=20:
        if k<=18:row=(P,)+row
        p,r,q,low,j,S=row
        Q=q;mid=0;extra=()
        starts=[r]
    else:
        p,r,u,v,q,Q,low,mid,t,y,h,m,*tail=row
        S=tail[-1];extra=tuple(zip(tail[:2*m:2],tail[1:2*m:2]))
        modulus=p//(11 if u else 1)//(13 if v else 1)
        starts=[x for x in range(r,p,modulus) if (not u or u>>(-x%11)&1) and (not v or v>>(-x%13)&1)]
    C=[factorial(i)*factorial(k-1-i) for i in range(k)]
    b=[1 if (low>>i)&1 else q if (mid>>i)&1 else Q for i in range(k)]
    base=b.copy()
    # Direct enumeration of one complete congruence cycle for each prime.
    for a in range(2,k):
        if any(a%d==0 for d in range(2,a)):continue
        H=a
        while H*a<=k:H*=a
        possible={(-z-w*p)%H for z in starts for w in range(H)}
        for i,F in enumerate(C):
            if i%H in possible:base[i]=lcm(base[i],ppart(F,a))
    for i,d in extra:base[i]=lcm(base[i],d)
    if k<21:
        t=(S-sum(base))%q+j*q;y=0;h=(S-sum(base)-t)//Q
    check(all(A%a==0 for a,A in zip(base,C)) and S==sum(base)+t+q*y+Q*h,'slope')
    return p,starts,q,Q,S,C,base,b,(t,y,h),low,mid

def setbits(x):
    while x:
        bit=x&-x
        yield bit.bit_length()-1
        x-=bit

def present(mask,x):return x>=0 and bool(mask>>x&1)

class Fiber:
    def __init__(self,ids,C,B,b,target):
        self.ids=ids
        self.t=target
        # Test each increment literally, retaining the coefficient for traceback.
        menus={}
        for i in ids:
            menu=[a for a in range(target+1) if (B[i]+b*a)%B[i]==0 and C[i]%(B[i]+b*a)==0]
            menus[i]=menu
        order=sorted(ids,key=lambda i:-len(menus[i]))
        order=order[1::2]+order[::2][::-1]
        self.order=order
        self.menus=menus
        possible=[1]
        clip=(1<<(target+1))-1
        for i in reversed(order):
            u=0
            for a in menus[i]:u|=possible[-1]<<a
            possible.append(u&clip)
        possible.reverse()
        self.prefix=[{0:1}]
        for j,i in enumerate(order):
            keep=set(target-a for a in setbits(possible[j+1]))
            last=self.prefix[-1]
            curr={}
            if len(keep)<=len(last):
                for t in keep:
                    w=0
                    for a in menus[i]:
                        if a>t:break
                        prev=last.get(t-a)
                        if prev:w|=prev<<(i*a)
                    if w:curr[t]=w
            else:
                for t,w in last.items():
                    for a in menus[i]:
                        if t+a>target:break
                        if t+a in keep:curr[t+a]=curr.get(t+a,0)|(w<<(i*a))
            self.prefix.append(curr)
        self.final=self.prefix[-1][target]
    def trace(self,z):
        t=self.t
        check(present(self.final,z),'requested absent bit')
        coeff={}
        for j in reversed(range(len(self.order))):
            i=self.order[j]
            for a in self.menus[i]:
                if a>t:break
                if present(self.prefix[j].get(t-a,0),z-i*a):
                    coeff[i]=a;t-=a;z-=i*a
                    break
            else:raise ArithmeticError('traceback')
        check(t==0 and z==0,'bad traceback origin')
        return coeff

def blocks(x,y,q):
    cols=[set() for _ in range(q)]
    for i in setbits(x):cols[i%q].add(i//q)
    z=-1
    for col in cols:
        s=0
        for a in col:s|=y<<a
        z&=s
    return z
def pair(x,y,q,w):
    for v in range(w%q,min(w+1,x.bit_length()),q):
        u=(w-v)//q
        if present(x,v) and present(y,u):return v,u
    raise ArithmeticError('bad decomposition')
def audit_row(k,P,row,trace):
    p,starts,q,Q,S,C,B,b,targets,low,mid=details(k,P,row)
    idx,period,slope,count,*z=trace
    check(period==p and slope==S and count==len(starts) and z[:count]==starts,'classes')
    mark=z[count:]
    W=sum(i*v for i,v in enumerate(B))
    lists=[[i for i in range(k) if g==(0 if low>>i&1 else 1 if mid>>i&1 else 2)] for g in range(3)]
    A,D,F=[Fiber(ids,C,B,a,t) for ids,a,t in zip(lists,(1,q,Q),targets)]
    r=Q//q
    if mid:
        Y=blocks(A.final,D.final,q)
        valid=blocks(Y,F.final,r)
    else:
        valid=blocks(A.final,F.final,Q)
    runs=list(zip(mark[::2],mark[1::2]))
    for l,h in runs:
        check(W<=l<h and (l-W)%Q==(h-W)%Q==0,'block boundaries')
        a=(l-W)//Q
        bspan=((1<<((h-l)//Q))-1)<<a
        check(valid&bspan==bspan,'unjustified block from C++')
    l,h=max(runs,key=lambda e:e[1]-e[0])
    examples=0
    for v in {l,(l+h)//2,h-1}:
        if mid:
            pre,v2=pair(Y,F.final,r,(v-W)//q)
            v0,v1=pair(A.final,D.final,q,pre*q+(v-W)%q)
        else:v0,v2=pair(A.final,F.final,Q,v-W);v1=0
        inc=A.trace(v0)|D.trace(v1)|F.trace(v2)
        coeff=[B[i]+inc[i]*b[i] for i in range(k)]
        check(sum(coeff)==S and sum(i*a for i,a in enumerate(coeff))==v,'traceback sum')
        for R in set(starts):
            for flip in (False,True):
                d=coeff[::-1] if flip else coeff
                residue=(-R-k+1)%p if flip else R
                phase=-(R*S+v) if flip else R*S+v
                for start in [residue or p,residue+p*(10**18+1)]:
                    z=[(start+i)*x for i,x in enumerate(d)]
                    check(lcm(*z)==prod(range(start,start+k)) and (sum(z)-phase)%(p*S)==0,'actual LCM or congruence failed')
                    examples+=1
    return len(runs),examples
def probes(k,rows):
    rng=Random(20261229+k)
    selected={0,len(rows)//2,len(rows)-1,rng.randrange(len(rows))}
    selected.add(max(range(len(rows)),key=lambda j:rows[j][-1]))
    if k>=21:
        selected.add(max(range(len(rows)),key=lambda j:rows[j][11]))
        for x in [2,3]:selected.add(max(range(len(rows)),key=lambda j:rows[j][x].bit_count()))
    return sorted(selected)
def main():
    root=Path(sys.argv[1]) if len(sys.argv)>1 else Path('../snapshot/research/sun-lcm')
    for k in (map(int,sys.argv[2:]) if len(sys.argv)>2 else range(14,23)):
        P,C,rows=inputs(root,k)
        picked=set(probes(k,rows))
        total=examples=0
        with open(f'tmp/r{k}') as f:
            for j,line in enumerate(f):
                if j not in picked:continue
                z=list(map(int,line.split()))
                check(z[0]==j+1,'line numbering')
                n,e=audit_row(k,P,rows[j],z)
                total+=n;examples+=e
                picked.remove(j)
        check(not picked,'unread samples')
        print('PASS',k,'rows',[i+1 for i in probes(k,rows)],'intervals',total,'actual LCM tests',examples,'cumulative CPU',round(time.process_time(),2),flush=True)
if __name__=='__main__':main()
