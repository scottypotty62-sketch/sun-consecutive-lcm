"""Adversarial endpoint checks for the one-region variant. Integer arithmetic."""
from math import factorial, isqrt
from fractions import Fraction as F

def cd(n,d):
    return (n+d-1)//d

def parameters(k):
    assert k>=4096
    l=k.bit_length()-1
    t=l+1
    X=2**(4*t)
    H=k//2
    h=H-1-2**t//32
    a=2*((k-1)//4)
    w=cd(7*k,20)
    b=1<<(l-4)
    m=cd(w+11+t,l-4)
    e=(l-4)*m
    N=cd(13*k,50)
    L=49*k//100
    lost=k//42
    assigned=4*k//25
    v=(k-1)//4
    assert (k-1)//4<=h<=(k-1)//2
    assert 1<=m and 200*m<=9*k
    assert w+11+t<=e and 100*e<=36*k and e<=v+v//2
    assert 2*b-1<=v//2 and 2<=b<k
    assert 42*l+w+14<=a
    assert a-14+(4*l-3)*N>l*(k-1)
    assert 2*(assigned+m+1)+1<H
    assert L >= assigned+m+1+lost+N
    assert 128 * 2**(4*l-3) == X
    assert X>=127000
    assert F(1,400)-F(127,2*X)>=F(1,500)
    return l,X,h,a,w,b,m,e,N,L

def factorial_tests(k):
    l,X,h,a,w,b,m,e,N,L=parameters(k)
    M=factorial(k-1)
    G=factorial((k-1)//2)
    C=max(factorial(h)*factorial(k-1-h),M//(M&-M))
    assert 1<<(4*k)<=M<=1<<(l*(k-1))
    assert C*(1<<a)<=M
    T=1<<e
    assert T==b**m and T>=2000*k*(1<<w)
    quot, rem = divmod(G,b**(m-1))
    assert rem==0 and all(quot%j==0 for j in range(1,2*b))
    R31=factorial(31)
    S0=(256*31*(C+k+3*T+k*isqrt(M))//R31+1)*R31
    assert S0<< (a-14) <= M
    assert S0<<(42*l+w) <=M
    for q in range(1,32):
        d=1<<(q.bit_length()-1)
        A=S0//d
        S=S0//q
        assert S0==A*d==S*q and 2*(S-S//256)>=A>=S
        assert 256*(C+k+3*T+k*isqrt(M))<=S
    A=S0
    n=0
    while 2*k*A+2>T:
        assert A>=1000*(1<<w)
        A=(128*A)//X
        n+=1
    assert n<=N
    print(k,'ell',l,'radix',b,'digits',m,'period exponent',e,
        'pairs',n,'budget',N,'remaining sites at least',L-4*k//25-k//42-m-1-N)

if __name__=='__main__':
    if not __debug__: raise RuntimeError('enable assertions')
    for k in range(4096,65537): parameters(k)
    for l in range(12,257):
        for k in (2**l,2**l+1,2**(l+1)-2,2**(l+1)-1):
            parameters(k)
    print('integer estimates through 65536 and four endpoints per block through ell=256')
    for k in (4096,4097,8191,8192,16383,16384,32767,32768):
        factorial_tests(k)
