"""Independent small lengths by polynomial fixed divisors and exact sumsets."""
from math import factorial,lcm,gcd,prod

def prefix(k,tail):
    F=factorial(k)
    u=F
    powers=[]
    for d in range(2,k+1):
        q=1
        while u%d==0:
            u//=d
            q*=d
        if q!=1:powers.append(q)
    assert u==1 and prod(powers)==F
    N=k+sum(a-1 for a in powers)
    assert N<=2**k-2
    # For k>=7 the compulsory prime powers and free divisors suffice.
    A=0
    ds=[i for i in range(1,min(F,tail)+1) if F%i==0]
    for _ in range(k-len(powers)):
        last=0
        for d in ds:
            if d+A-1<=last:continue
            if d-1>last+1:break
            last=d+A-1
        A=last
    if N+A+1>=tail:return N
    # Directly compute attainable (LCM,sum) pairs for all lower k.
    mask=(1<<tail)-1
    covered=0
    for r in range(1,tail):
        W=prod(range(r,r+k))
        options=[i for i in range(1,tail)if W%i==0]
        states={1:1}
        for _ in range(k):
            nxt={}
            for x in options:
                for m,sums in states.items():
                    v=lcm(x,m)
                    nxt[v]=nxt.get(v,0)|((sums<<x)&mask)
            states=nxt
        covered|=states.get(W,0)
        if covered==mask^((1<<N)-1):return N
    raise RuntimeError("initial interval incomplete")

def divisors(m,b):
    return [x for x in range(1,b+1)if m%x==0]

def powers(k):
    for p in range(2,k):
        if any(p%d==0 for d in range(2,p)):continue
        q=p
        while q*p<=k:q*=p
        yield p,q

def menus(k,P,R,b):
    rows=[]
    maxima={}
    for p,h in powers(k):
        # Truncate at the first prime power above k. No two positions can
        # be divisible by that power, so truncation preserves the maximizers.
        support=set()
        for t in range(p*h//gcd(P,p*h)):
            vals=[gcd(p*h,R+t*P+i) for i in range(k)]
            top=max(vals)
            support.update(i for i,w in enumerate(vals) if w==top)
        maxima[p]=support
    for i in range(k):
        # For this degree k-1 polynomial, its gcd at k consecutive arguments
        # divides every integral value by the vanishing kth difference.
        cap=gcd(*(prod(R+t*P+j for j in range(k)if j!=i) for t in range(1,k+1)))
        A=factorial(i)*factorial(k-1-i)
        assert cap%A==0
        need=1
        for p,h in powers(k):
            if i in maxima[p]:
                d=A
                while d%p==0:d//=p;need*=p
        row=tuple(x for x in range(need,b+1,need) if cap%x==0)
        if not row:return ()
        rows.append((i,row))
    return tuple(sorted(rows,key=lambda item:(len(item[1]),-item[0])))

def moment(rows,slopes):
    if not rows:return {}
    # Backward reachable *remaining* totals.
    feasible=[set() for _ in range(len(rows)+1)]
    feasible[0]={0}
    for j,(_,row) in enumerate(rows):
        hi=max(slopes)
        feasible[j+1]={v+x for v in feasible[j] for x in row if v+x<=hi}
    # Forward through the reversed rows, storing first moments.
    states={0:1}
    for j in reversed(range(len(rows))):
        i,row=rows[j]
        nxt={}
        allowed={S-w for S in slopes for w in feasible[j]}
        for x in row:
            for v,m in states.items():
                if v+x in allowed:nxt[v+x]=nxt.get(v+x,0)|(m<<(x*i))
        states=nxt
    return states

def audit(k,P,slopes):
    slopes=[s for s in slopes if s>=k]
    M=lcm(*slopes)
    N=prefix(k,(k-1)*max(slopes))
    seen=0
    cache={}
    for R in range(P):
        key=menus(k,P,R,max(slopes))
        if key not in cache:cache[key]=moment(key,slopes)
        for S,B in cache[key].items():
            assert S in slopes and B.bit_length()<=(k-1)*S and not B&1
            z=B<<(R*S)
            mask=(1<<(P*S))-1
            pattern=(z&mask)|(z>>(P*S))
            assert pattern<=mask
            # Pack translated arithmetic progressions by disjoint repetitions.
            for a in range(0,P*M,P*S):seen|=pattern<<a
    assert seen==(1<<(P*M))-1
    print('k',k,'minimum',N,'tail',(k-1)*max(slopes),'all residues',P*M,flush=True)

if not __debug__:raise RuntimeError("Python assertions must be enabled")
for k,(P,slopes) in enumerate([(12,divisors(120,10)),(12,divisors(72,18)),
        (12,divisors(240,24)),(60,divisors(60,60)),(60,divisors(120,120)),(120,[720]),(60,[1575])],3):
    audit(k,P,slopes)
