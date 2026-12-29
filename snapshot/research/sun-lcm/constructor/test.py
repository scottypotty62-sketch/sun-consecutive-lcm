"""Round-trip tests at representative boundaries. Run after extracting the whole archive."""
from pathlib import Path
import json
import math
import os,subprocess,sys
from random import Random
if not __debug__:raise RuntimeError('Enable assertions')
root=Path(__file__).resolve().parents[1]
os.chdir(root)
sys.path.insert(0,str(root))
sys.dont_write_bytecode=True
from construct import initial,early
def check(k,n,expected):
    p=subprocess.run([sys.executable,'-B','construct.py',str(k),str(n),'--json'],text=True,capture_output=True)
    if p.returncode:raise RuntimeError((k,n,p.stderr[-790:]))
    d=json.loads(p.stdout)
    assert d['possible']==expected and d['k']==k and int(d['target'])==n
    if expected:
        terms=list(map(int,d['terms']))
        r=int(d['start'])
        assert r>=1 and len(terms)==k and min(terms)>=1 and sum(terms)==n
        assert math.lcm(*terms)==math.prod(range(r,r+k))
rng=Random(507228)
if sys.argv[1:]!=['small']:
    total=0
    for k in range(3,201):
        N,p=initial(k)
        f=math.factorial(k)
        for t in [N,N+f-1]+[N+rng.randrange(f)for i in range(14)]:
            r,lst=early(k,t,N,p)
            assert r==1 and len(lst)==k and min(lst)>0 and sum(lst)==t and math.lcm(*lst)==f
            total+=1
    print('PASS first interval, endpoints and random values',total,flush=True)
    for k in [3,9,10,11,23,49,50]:
        N,_=initial(k)
        check(k,N-1,False)
        check(k,N,True)
    print('PASS seven minimum and seven impossibility tests',flush=True)
    for k in list(range(23,50))+[50,51,53,54,70,128]:
        N,_=initial(k)
        check(k,N+math.factorial(k),True)
        check(k,rng.randrange(10**91,10**92),True)
        print('PASS tail',k,flush=True)
if sys.argv[1:]!=['large']:
    for k in range(3,23):
        N,_=initial(k)
        check(k,N+math.factorial(k),True)
        check(k,rng.randrange(10**75,10**76),True)
        print('PASS small tail',k,flush=True)
