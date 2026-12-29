"""Emit compact coverage walks from a set of supplied half-open pairs."""
from pathlib import Path
from gen_bands import rows
import json,sys
from math import lcm

def generate(k,batch=72):
    src=rows(f'short{k}')
    T=lcm(*(P*S for P,S,_,_ in src.values()))
    ids=sorted(map(int,json.loads(Path(f'needed{k}.json').read_text())))
    steps=json.loads(Path(f'steps{k}.json').read_text())
    bits={}
    def tree(keys,low=0,d=0):
        if len(keys)==1:
            i=keys[0];P,S,R,_=src[i]
            bits[i]=low,d
            return f'(.leaf {S*P} {S*R} needed{k}_{i})',f'h{i}'
        m=len(keys)//2
        a,x=tree(keys[:m],low,d+1)
        b,y=tree(keys[m:],low+(1<<d),d+1)
        return f'(.fork {a}\n    {b})',f'⟨{x},{y}⟩'
    book,valid=tree(ids)
    out=f'''import SunBandPath
import SunBands{k}

/-!
# Conditional interval coverage at length {k}

Each low bit in a 24-bit instruction selects the orientation. The
other bits locate one of the supplied intervals. The kernel checks
every link and the final endpoint. Only local interval hypotheses
remain in the statement.
-/

namespace SunBands
open SunRows
set_option maxRecDepth 32000
set_option maxHeartbeats 90000000

private def cat{k} : Book :=
  {book}

'''
    def instruction(s):
        x,u,i,j,r=s
        lo,d=bits[i]
        code=2*(lo+(j<<d))+r
        assert code<(1<<24)
        return code
    calls=[]
    for j,i in enumerate(range(0,len(steps),batch)):
        section=steps[i:i+batch]
        code=sum(instruction(s)<<(24*t)for t,s in enumerate(section))
        start=section[0][0];end=min(T,section[-1][1])
        name=f'hop{k}_{j+1}'
        out+=f'''private theorem {name} (h : Certified {k} {T} cat{k}) :
    Run {k} {T} {T} {start} {end} :=
  chunk (by decide) h {len(section)} {hex(code)} (by decide +kernel)

'''
        calls.append(f'({name} h)')
    def joins(v):
        if len(v)==1:return v[0]
        n=len(v)//2
        return f'(connect {joins(v[:n])} {joins(v[n:])})'
    xs=[f'(h{i} : Needed{k}_{i})'for i in ids]
    args='\n    '.join(' '.join(xs[i:i+3])for i in range(0,len(xs),3))
    out+=f'''private theorem total{k} (h : Certified {k} {T} cat{k}) : Cover {k} :=
  finish (by decide) {joins(calls)}

theorem cover{k}
    {args} : Cover {k} :=
  total{k} {valid}

#print axioms cover{k}
end SunBands
'''
    Path(f'SunCover{k}.lean').write_text(out)

if __name__=='__main__':generate(int(sys.argv[1]))
