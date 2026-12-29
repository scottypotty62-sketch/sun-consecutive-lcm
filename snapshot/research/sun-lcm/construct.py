#!/usr/bin/env python3
"""Construct an actual tuple for Sun's LCM problem, and check it directly.

Examples: python3 construct.py 11 1000000000
          python3 construct.py 23 factorial+100000000000000
          python3 construct.py 50 factorial+100000000000000000000 --summary
"""
import argparse
import json
import math
from fractions import Fraction
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent

def initial(k):
    powers=[]
    for p in range(2,k+1):
        if any(p%d==0 for d in range(2,math.isqrt(p)+1)):continue
        v=0; t=k
        while t:
            t//=p
            v+=t
        powers.append((p,p**v))
    return k+sum(x-1 for _,x in powers),dict(powers)

def early(k,n,N,powers):
    """Use the radix digits from the proof, reducing the residual below each P_j."""
    residual=n-N
    P=math.factorial(k)
    assert 0<=residual<P
    terms=[]
    for j in range(1,k+1):
        P//=j
        h=powers.get(j+1,1)
        a=min(j,(residual+h)//P)
        x=a*P if a else h
        residual-=x-h
        assert 0<=residual<P
        terms.append(x)
    assert residual==0
    return 1,tuple(terms)

def medium(k,n):
    name='integer' if k<33 else 'intermediate'
    sys.path.insert(0,str(HERE/name))
    import witnesses as w
    import verify as v
    schedule=json.loads((HERE/'constructor'/(name+'.json')).read_text())[str(k)]
    paths={int(j):[(int(row[0]),*map(Fraction,row[1:])) for row in path] for j,path in schedule.items()}
    if k>=33:
        return w.witness(n,k,v.SPECIAL.get(k,v.DEFAULT),[paths[j] for j in range(1,len(paths)+1)],return_terms=True)
    # Check only the actual valuation class at the most expensive assigned site.
    S,options=v.PLANS[k]
    K=k-1
    r=(2*n-S*(K-1))//(2*S)
    x,_,_,c,free=w.block(n,k,r)
    i=max(set(range(k))-free,key=c.__getitem__)
    state=v.ref_case(k,x[i])
    P,prices=v.coefficient_table(k)
    mask=sum(1<<j for j,t in enumerate(state) if t and not
             (t==1 and v.layers(k,j)>1 and abs(2*i-K)>P[j]))
    best=None
    if v.check_price(k,S,v.residue_bounds(k),i,prices[i][mask],*v.initial_bounds(k,1)):
        best=(1,i)
    else:
        for dm in options:
            if dm==1:continue
            fields=v.refined_options(k,state,dm)
            if fields is None:continue
            centre=round(Fraction(K,2)+Fraction(2*i-K,2*dm))
            for j0 in (centre,centre+1,centre-1):
                if not 0<=j0<=K:continue
                ep=abs((2*j0-K)*dm+K-2*i)+1
                if ep<=v.refined_allowed(k,state,dm,j0,fields):
                    best=(dm,j0)
                    break
            if best:break
    assert best is not None
    return w.witness(n,k,(paths,{(i,state):best}),forced=i,return_terms=True)

def large(k,n):
    from referee.examples import Setup
    with TemporaryDirectory() as tmp:
        exe=Path(tmp)/'block'
        subprocess.run(['g++','-std=c++17','-O3',str(HERE/'referee/block.cpp'),'-lgmpxx','-lgmp','-o',str(exe)],check=True)
        return Setup(k).run(n,str(exe),return_terms=True)

def main():
    parser=argparse.ArgumentParser(description=__doc__,formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('k',type=int,help='length in the practical range 3 to 8192')
    parser.add_argument('target',help='nonnegative decimal sum, min, sun, factorial or factorial+an_integer')
    modes=parser.add_mutually_exclusive_group()
    modes.add_argument('--summary',action='store_true',help='suppress the full list of terms')
    modes.add_argument('--json',action='store_true',help='return integers as exact decimal strings')
    args=parser.parse_args()
    k=args.k
    if not 3<=k<=8192:parser.error('The example tool supports 3 ≤ k ≤ 8192.')
    if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(70000)
    N,powers=initial(k)
    F=math.factorial(k)
    def decimal(s):
        if not (s.isascii() and s.isdecimal() and len(s)<=60000):
            parser.error('Use a nonnegative decimal integer of at most 60,000 digits.')
        return int(s)
    value=args.target
    if value=='min':n=N
    elif value=='sun':n=(1<<k)-2
    elif value=='factorial':n=F
    elif value.startswith('factorial+'):n=F+decimal(value[10:])
    else:n=decimal(value)
    obj={'k':k,'target':str(n),'minimum':str(N),'possible':n>=N}
    if n<N:
        if args.json:print(json.dumps(obj))
        else:print(f'Impossible. The minimum at k = {k} is {N}.')
        return
    if n<N+F:start,terms=early(k,n,N,powers)
    elif k<=22:
        from witness.solve import solve
        start,terms=solve(k,n,HERE)
    elif k<=49:start,terms=medium(k,n)
    else:start,terms=large(k,n)
    assert len(terms)==k and min(terms)>=1 and start>=1 and sum(terms)==n
    # For every large-tail construction, block.cpp has also recomputed the lcm
    # and consecutive product via balanced GMP trees. For the initial interval
    # and small and medium lengths we can check both directly in Python.
    if k<50 or n<N+F or (k<=100 and n.bit_length()<15000):
        assert math.lcm(*terms)==math.prod(range(start,start+k))
    if args.json:
        obj.update({'start':str(start),'terms':list(map(str,terms)),'sum_checked':True,'lcm_checked':True})
        print(json.dumps(obj))
    else:
        print(f'Verified {k} positive integers with sum {n}.')
        print(f'Their least common multiple is the product of {start} through {start+k-1}.')
        if not args.summary:print('Summands\n' + ' '.join(map(str,terms)))

if __name__=='__main__':main()
