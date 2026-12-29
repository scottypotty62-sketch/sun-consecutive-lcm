"""Randomly compare period chains and subtraction against literal residues."""
from random import Random
from math import lcm
import union
def main():
    rnd=Random(207663)
    trials=2200
    for _ in range(trials):
        strides=set(rnd.choices([6,7,10,11,12,15,20,21,30,44,60,66],k=rnd.randint(2,7)))
        m=lcm(*strides)
        goal=set(range(m))
        spans={}
        for p in strides:
            direct=set()
            stripes=[]
            for _ in range(rnd.randrange(7)):
                a=rnd.randrange(-2*p,3*p)
                b=a+rnd.randint(1,max(1,p//3))
                union.put(stripes,p,a,b)
                direct.update(v%p for v in range(a,b))
                if rnd.randrange(3)==0:
                    union.put(stripes,p,1-b,1-a)
                    direct.update(-v%p for v in range(a,b))
            goal.difference_update(x for v in direct for x in range(v,m,p))
            spans[p]=union.join(stripes)
        for mode in [0,1]:
            gaps,_=union.cover(m,spans,verbose=False,mode=mode)
            actual={v for a,b in gaps for v in range(a,b)}
            union.check(goal==actual,('period chain',strides))
    print('PASS period-chain tests',trials,'instances, 2 orders')
if __name__=='__main__':main()
