"""Exact four-site check, transposed by total and desired inner sum.

The trusted core uses unbounded nonnegative Python integers as bitsets.
A bit at x represents reachability of the exact integer x.
"""
from enumerate import common
from functools import lru_cache
import sys, time

def require(x):
    if not x:
        raise ValueError("required condition failed")

def verify(k,L,U,Dmax,J):
    F=common(k)
    # Individual summands are in [1,U+J] because their pair sum is.
    divisor=[i for i in range(1,U+J+1) if F%i==0]
    isdiv=set(divisor)
    @lru_cache(maxsize=None)
    def parts(t):
        hits=tuple(i for i in divisor if t-i in isdiv)
        return hits,sum(1<<i for i in hits)
    all_misses=[0]*(J+1)
    initial=0
    tests=0
    last=None
    for S in range(2*L,2*U+1):
        lo=max(L,S-U)
        hi=min(U,S-L)
        starts=(1<<(hi+1))-(1<<lo)
        x0=S//2
        @lru_cache(maxsize=None)
        def possible(t):
            # A=x+u, C=y+v; x+y=floor(S/2)+t; u+v=S-(x+y).
            # Thus union of the shifted sets of all u yields precisely all A.
            a,b=parts(x0+t),parts(S-x0-t)
            if len(a[0])>len(b[0]):a,b=b,a
            yes=0
            for x in a[0]:
                yes|=b[1]<<x
            return yes
        for h in range(-(Dmax//2),Dmax//2+1):
            first=starts & ~possible(h)
            initial+=first.bit_count()
            for D in range(max(2,2*abs(h)),Dmax+1):
                tests+=hi-lo+1
                bad=first
                all_misses[0]+=bad.bit_count()
                for j in range(1,J+1):
                    if not bad:break
                    # If j>0 then a=A-j, so use a right shift. For -j use a left shift.
                    bad&=~((possible(h+j*D)>>j) | (possible(h-j*D)<<j))
                    all_misses[j]+=bad.bit_count()
                    if j==J-1 and bad:
                        a=(bad&-bad).bit_length()-1
                        last=(a,S-a,h,D)
                if bad:raise ValueError((k,S,h,D,(bad&-bad).bit_length()-1))
        possible.cache_clear()
    require(tests==(U-L+1)**2*sum(2*(D//2)+1 for D in range(2,Dmax+1)))
    require(all_misses[-1]==0)
    print(f"G({k})={F}    L={L} U={U} Dmax={Dmax}",flush=True)
    print("Full quadruples",tests,"initial triples missed",initial,flush=True)
    print("Remaining quadruples by j budget",all_misses,"last witness",last,flush=True)
    return initial, all_misses

if __name__=='__main__':
    for x in [(32,256,2658,47,2),(23,128,1660,30,5)]:
        t=time.monotonic()
        verify(*x)
        print("elapsed seconds",round(time.monotonic()-t,2),flush=True)
