from math import factorial,lcm,gcd,prod
def primes(k):
    return [j for j in range(2,k) if all(j%d for d in range(2,j))]
def fac(n):
    a={}
    for p in primes(50):
        b=0
        while n%p==0:n//=p;b+=1
        if b:a[p]=b
    assert n==1
    return a
def common(k):
    M=factorial(k-1)
    G=gcd(M,factorial(k)//lcm(*range(1,k//2+1)))
    return G
def candidates(k):
    G=common(k)
    if k>32 and k not in [33,34,37]:return [G]
    return sorted({lcm(G,factorial(i)*factorial(k-1-i)) for i in range(k)})
def prog():
    for k in range(23,50):
        sets=[fac(x)for x in candidates(k)]
        counts=[prod(a+1 for p,a in s.items()) for s in sets]
        cntodd=[counts[j]//(s[2]+1) for j,s in enumerate(sets)]
        print(k,len(sets),min(counts),max(counts),sum(counts),'odd',max(cntodd),'bits', max((x//(x&-x)).bit_length() for x in candidates(k)))
if __name__=='__main__': prog()
