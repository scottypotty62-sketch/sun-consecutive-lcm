"""Split the reduced coverage walk for 16 into self-contained Lean modules.
Run after select_bands.py and gen_bands.py from a scratch copy of this folder.
No data files are read by Lean. No local rows are asserted as axioms.
"""
import sys,json
from math import lcm
from pathlib import Path
from gen_bands import rows
T=522547200000
K=16
stage=Path(sys.argv[1]);stage.mkdir(exist_ok=True,parents=True)
src=rows('short16')
assert T==lcm(*(p*s for p,s,r,v in src.values()))
required=json.loads(Path('needed16.json').read_text())
steps=json.loads(Path('steps16.json').read_text())
ids=sorted(map(int,required))
assert len(steps)==85348 and len(ids)==1220 and steps[0][0]==0 and steps[-1][1]>=T
assert all(a[1]==b[0] for a,b in zip(steps,steps[1:]))
width=78
ng=60
bits={}
def tree(keys,low=0,d=0):
 if len(keys)==1:
    i=keys[0];P,S,R,_=src[i]
    bits[i]=low,d
    return f'(.leaf {S*P} {S*R} needed16_{i})',f'Needed16_{i}',f'SunSixteen.row_{i}'
 m=len(keys)//2
 a,x,s=tree(keys[:m],low,d+1); b,y,t=tree(keys[m:],low+(1<<d),d+1)
 return f'(.fork {a}\n    {b})',f'({x} ∧ {y})',f'⟨{s},{t}⟩'
book,valid,proof=tree(ids)
def gen(name,imports,text,public=True):
 code=''.join(f'import {dep}\n'for dep in imports)+f'''
namespace SunBands
open SunRows
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000
set_option Elab.async false

{text}
end SunBands
'''
 path=stage/(name+'.lean')
 if not path.exists() or path.read_text()!=code:path.write_text(code)
 if public:print(name)
gen('SunIndex16',['SunBandPath','SunBands16'],f'''/- The leaves are the interval lists. A branch bit chooses one child. -/
def cat16 : Book :=
  {book}

def Premises16 : Prop :=
  {valid}

theorem certified16 (h : Premises16) : Certified 16 {T} cat16 := h

#print axioms certified16
''')
def chain(calls):
 if len(calls)==1:return calls[0]
 n=len(calls)//2
 return f'(connect {chain(calls[:n])} {chain(calls[n:])})'
def instr(s):
 x,u,i,j,r=s
 lo,d=bits[i];c=2*(lo+(j<<d))+r
 assert 0<=j<len(required[str(i)]) and r in (0,1) and c<(1<<24)
 return c
tiles=[];deps=[]
for number,t in enumerate(range(0,len(steps),width*ng),start=1):
 part=steps[t:t+width*ng]
 name=f'SunWalk16G{number:02}'
 body=f'/- Steps {t+1} through {t+len(part)} in the global interval cover. -/\n'
 calls=[]
 for i,u in enumerate(range(0,len(part),width)):
    group=part[u:u+width]
    x=group[0][0];end=min(T,group[-1][1])
    n=f'hop16_{number}_{i}'
    code=sum(instr(s)<<(24*j) for j,s in enumerate(group))
    body+=f'''
private theorem {n} (h : Certified 16 {T} cat16) :
    Run 16 {T} {T} {x} {end} :=
  chunk (by decide) h {len(group)} {hex(code)} (by decide +kernel)
'''
    calls.append(f'({n} h)')
 n=f'walk16_{number}'
 body+=f'''
theorem {n} (h : Certified 16 {T} cat16) :
    Run 16 {T} {T} {part[0][0]} {min(T,part[-1][1])} :=
  {chain(calls)}

#print axioms {n}
'''
 gen(name,['SunIndex16'],body);deps.append(name);tiles.append(f'({n} h)')
gen('SunCover16',deps,f'''/- Every step and junction is checked. The local hypotheses are explicit. -/
theorem cover16 (rows : Premises16) : Cover 16 := by
  have h := certified16 rows
  exact finish (by decide) {chain(tiles)}

#print axioms cover16
''')
gen('SunComplete16',['SunCover16','Sieve16'],f'''theorem complete16 : SunRows.Cover 16 :=
  cover16 {proof}

#print axioms complete16
''',False)
