"""Recompute the finite numbers in the hand calculation in Necessity.md."""
from math import factorial, prod, gcd

A = [factorial(j)*factorial(12-j) for j in range(13)]
def compulsory(P,i):
    return [prod(gcd(a,p**12) for p,H in [(2,8),(3,9),(5,5),(7,7),(11,11)]
                 if (j-i)%gcd(P,H)==0) for j,a in enumerate(A)]

assert 81259200//(30*518412)==5
assert all(any((z-k)%7==0 or (z+k)%7==0 for z in (1,11,19)) for k in range(1,7))
for d,cases in enumerate(([0,5],[1,4],[2,3],[2,3],[1,4]),1):
    assert cases==[i for i in range(7) if (6-i-d)%7==0 or (6-i+d)%7==0]
assert compulsory(30,5)[11]==1596672 and 5*604800+11*1596672>5*2708640+19
assert sum(compulsory(30,4))==1433240
B = compulsory(60,4)
assert B==[78848,6237,7,7,967680,7,1,189,7168,35,567,77,78848]
assert sum(B)==1139671 and sum((j-4)*b for j,b in enumerate(B))==330024
assert [a//b for a,b in zip(A[:3],B[:3])]==[6075,6400,1036800]
assert all(6400%x for x in [11,12,13,14,15,17,18,19])
assert 2*B[0]==157696
assert [m*B[1] for m in (15,19)]==[93555,118503]
limit=118225
assert 2*limit+93555==330005 and 118503>limit
assert (sum(B)+limit)*60==75473760
assert 81259200*1000<1077*75473760
print('PASS. The hand argument gives T >= 75,473,760 under the SunRows certificate rules.')
