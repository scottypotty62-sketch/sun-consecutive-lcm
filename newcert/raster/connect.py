"""Translate index lists into untrusted local claims for the interval walk.
Run from the package root. Nothing here is used by Lean except the generated
data. The kernel must verify every interval and every divisor.
"""
import sys,json,gzip
from pathlib import Path
from math import lcm
from collections import defaultdict
sys.path.insert(0,'snapshot/research/sun-lcm/small/replay14-15')
from verify import bounds,ones
def choose(maps,target):
    needed=[]
    while target:
       j=max(maps,key=lambda x:((target&maps[x]).bit_count(),-x))
       assert maps[j]&target
       target&=~maps[j]
       needed.append(j)
    return tuple(sorted(needed))
def connectors(row,pairs):
    R,P,k=row['r'],row['p'],row['k']
    idx=row['id']
    U=row['left'];V=row['right']
    q=row['q'];mask=row['mask']
    S=row['s']
    base=[]; needs=[]; w=0
    for i,n,A in bounds(k,P,R):
       sc=1 if mask>>i&1 else q
       side=U if mask>>i&1 else V
       m=lcm(n,sc);w+=i*m
       start=m+sc*side['offset'][str(i)]
       assert A%start==start%n==0
       base.append(start);needs.append(n)
    d=U['d'];Q=q*V['d']
    assert sum(base)+d*U['t']+Q*V['t']==S
    off=sum(i*m for i,m in enumerate(base))+d*U['t']*U['l']+Q*V['t']*V['l']-w
    assert off>=0
    goal=0
    for a,b in pairs:
        assert w<=a<b and (a-w)%Q==0 and (b-w)%Q==0
        goal|=((1<<((b-a)//Q))-1)<<((a-w)//Q)
    L=int(U['bits'],16);H=int(V['bits'],16)
    cols=[{} for _ in range(Q)]
    for x in ones(L):
        j,r=divmod(off+d*x,Q)
        cols[r][j]=H<<j
    panels=defaultdict(int)
    for r,opts in enumerate(cols):
       panels[choose(opts,goal)]|=1<<r
    sel=[] if d==1 else list(ones(L))
    rules=', '.join(f'(0x{m:x}, {list(js)})' for js,m in sorted(panels.items()))
    pp=f"⟨{d}, {Q}, {off}, {sel}, 0x{goal:x}, [{rules}]⟩"
    return base,needs,w,pp,len(panels)
def make(row,pairs,T):
    R,P,k,S,i=map(row.get,['r','p','k','s','id'])
    base,needs,w,pan,n=connectors(row,pairs)
    l,r=(row[k]['l'] for k in ['left','right'])
    label=f'K{k}R{i:03}'
    name='Local'+label
    txt=f"""import SunRasterBands
import Raster{k}R{i:03}

namespace SunCheck{k}
open SunRaster SunBands
set_option maxRecDepth 18000
set_option maxHeartbeats 30000000
set_option Elab.async false

def need{i} : Fin {k} → ℕ := !{needs}
def base{i} : Fin {k} → ℕ := !{base}
def panels{i} : Panels := {pan}

theorem inputs{i} :
    Inputs {T} {P} {R} {S} {w} {l} {r} need{i} base{i} gridL{i} gridH{i} panels{i} := by
  decide +kernel

theorem rows{i} : panels{i}.ok gridL{i}.out gridH{i}.out = true := by decide +kernel

theorem selected{i} : Needed{k}_{i} :=
  bands doneL{i} doneH{i} inputs{i} rows{i}
    (xs := needed{k}_{i}) (by decide +kernel)

end SunCheck{k}
#print axioms SunCheck{k}.selected{i}
"""
    return name,txt,n
def main(k,output):
    ds=Path(__file__).parent
    data=json.load(gzip.open(ds/f'k{k}.json.gz'))
    required=json.load(open(ds/f'needed{k}.json'))
    T={14:5443200000,15:25401600000}[k]
    seq=[];counts=[]
    output.mkdir(exist_ok=True,parents=True)
    for row in data:
       key=str(row['id'])
       if key in required:
          name,txt,n=make(row,required[key],T)
          seq.append((row['id'],name))
          counts.append(n)
          (output/(name+'.lean')).write_text(txt)
          print(name)
    assert len(seq)==len(required)
    print('panels',sum(counts),'largest',max(counts),file=sys.stderr)
    deps=''.join(f'import {name}\n' for _,name in seq)
    proofs=' '.join(f'selected{i}' for i,_ in seq)
    name=f'SunComplete{k}'
    (output/(name+'.lean')).write_text(deps+f"""
namespace SunCheck{k}

theorem cover : SunRows.Cover {k} :=
  SunBands.cover{k} {proofs}

end SunCheck{k}
#print axioms SunCheck{k}.cover
""".replace('namespace SunCheck',f'import SunCover{k}\n\nnamespace SunCheck'))
    print(name)
if __name__=='__main__':main(int(sys.argv[2]),Path(sys.argv[1]))
