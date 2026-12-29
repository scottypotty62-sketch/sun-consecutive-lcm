"""Recompute all 231 numerical schedules for the witness utility, in a clean process."""
from pathlib import Path
import json, sys, os, tempfile
from fractions import Fraction
if not __debug__: raise RuntimeError('Please enable assertions')
sys.dont_write_bytecode=True
directory=Path(__file__).resolve().parent
group=sys.argv[1]
assert group in ('integer','intermediate')
sys.path.insert(0,str(directory.parent/group))
import verify as v
with tempfile.TemporaryDirectory() as temp:
    exe=Path(temp)/'profiles'
    v.compile_local(exe,'profiles')
    raw=v.read_rows(exe)
schedules={}
for k in range(v.FIRST,v.LAST+1):
    if group=='integer':
        S,params=v.PLANS[k]
        plans={d:v.descent(k,len(v.primes(k))-sav,d*S,*args,raw,*v.initial_bounds(k,d))
               for d,(sav,*args) in params.items()}
    else:
        plans=dict(enumerate(v.check_one(k,v.SPECIAL.get(k,v.DEFAULT),raw),1))
    schedules[k]={d:[[str(y) for y in row] for row in st] for d,st in plans.items()}
f=directory/(group+'.json')
content=json.dumps(schedules,sort_keys=True,indent=1)+'\n'
if '--write' in sys.argv: f.write_text(content)
else: assert f.read_text()==content, f
print(group,'matched',sum(map(len,schedules.values())),'plans')
