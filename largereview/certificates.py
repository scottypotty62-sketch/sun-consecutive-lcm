"""Independent checking and conversion of the ratio and mantissa tables."""
import sys,subprocess,tempfile
from math import factorial,prod
from pathlib import Path
from input import ROOT,check,raw

def pairs(X,ys):
    U=V=1
    for u,v in ys:
        check(u>=v>0 and X*V*u<=(X+1)*U*v,('ratio test',X,u,v))
        U*=u; V*=v
    check((X+1)*U>=2*X*V,('insufficient final ratio',X))
    return U,V

def buckets(lines):
    # Two independent loops separate the conversion of the certificate
    # and the check of the rows returned by the C++ verifier.
    data=''
    for i,(x,_,a,b,powers) in lines:
        check(len(powers)%2==0,('factorization',i))
        data+=' '.join(map(str,[i,x,a,b,len(powers)//2]+powers))+'\n'
    with tempfile.TemporaryDirectory() as td:
        exe=Path(td)/'buckets'
        subprocess.run(['g++','-std=c++17','-O3','-Wall','-Wextra',
             str(ROOT/'buckets.cpp'),'-o',str(exe)],check=True)
        out=subprocess.check_output([str(exe)],input=data,text=True)
    rows=[tuple(map(int,s.split())) for s in out.splitlines()]
    check(len(rows)==len(lines),'missing cyclic rows')
    for (i,(x,*_)),(j,y,n,z) in zip(lines,rows):
        check(i==j and x==y and n>=z>=1,('row mismatch',i))
    print('cyclic',len(rows),'rows,',sum(r[2] for r in rows),'mantissas,',
          sum(r[3] for r in rows),'nonempty buckets')
    return rows

def read_finite(full=True):
    data=raw('nets.json')
    check(len(data)==105,'expected 105 certificates')
    cyc=[(i,row) for i,row in enumerate(data)if len(row)==5]
    if full: buckets(cyc)
    tests=[]
    for i,row in enumerate(data):
        if len(row)==5:
            X,_,a,b,pows=row
            check(all(p%2 for p in pows[::2]),('F not odd',i))
            F=prod(p**e for p,e in zip(pows[::2],pows[1::2]))
            V=1<<b; U=(F+(1<<a)-1)>>a; Q=F<<(b-a)
        else:
            e,q=row
            X=1<<e
            check(len(q)%2==0,('pair count',i))
            U,V=pairs(X,zip(q[::2],q[1::2])); Q=U*V
        check(X>1 and min(U,V,Q)>0,('invalid test row',i))
        tests.append((X,U,V,Q,i+1))
        tests.append((X,V,2*U,Q,-(i+1)))
    # Q*2^ceil(log_2 k) must divide G before using a row at k.
    print('ratio',len(data)-len(cyc),'finite rows,',len(tests),'orientations incl. cyclic')
    return sorted(tests,key=lambda t:(-t[0],t[1],t[2],t[4]))

def dyadic():
    data=raw('dyadic.json')
    check(sorted(map(int,data))==[4096,8192,16384],'dyadic range')
    for ell in (12,13,14):
        k=1<<ell
        e,xs=data[str(k)]
        X=1<<(4*ell+4)
        check((1<<e)==X,'wrong precision')
        U,V=pairs(X,[(x*x,x*x-1) for x in xs])
        check(X<=V<=U and U**20<=1<<(7*k),('dyadic size',k))
        check(factorial((k-1)//2)%(U*V*(1<<(ell+1)))==0,('dyadic factorial',k))
        print('dyadic',k,'pairs',len(xs),'U bits',U.bit_length(),'V bits',V.bit_length())

if __name__=='__main__':
    read_finite()
    dyadic()
