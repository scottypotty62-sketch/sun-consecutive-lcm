"""Generate each length's shared profile and its Lean checks."""
from pathlib import Path
import json
from uppers import unpack,grid,ext_moduli,powers
from enumerate import common
from functools import lru_cache

@lru_cache(None)
def maps(k):
    src=common(35)
    levels={j:x for row in open('required.tsv') for F,j,x in [list(map(int,row.split()))]if F==src}
    for j in range(min(levels),max(levels)+1): levels.setdefault(j,1)
    factor=common(k)//src
    choices={}
    for t in powers(factor,factor):
        b=t.bit_length()-1
        choices[b]=min(t,choices.get(b,t))
    out={}
    for d,t in sorted(choices.items()):
        for a,x in levels.items():
            s=a if t==1<<d else a-1
            if s not in levels:continue
            q=min(x,levels[s])
            if a+d not in out or q>out[a+d][0]:out[a+d]=(q,t,s,a)
    return out

def construct(k,req,need):
    out='import SunFields\n'
    if k<35:out+=f'import SunFields{k}\n'
    else:
        out+='import SunNet35\n'
        if need:out+=f'import SunSupplement{k}\n'
    out+=f'''
/-! Shared divisor profile for the length {k} schedules. -/

namespace SunProfile
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

'''
    out+=f'def p{k} : Grid := {grid(common(k),req)}\n'
    if k<35 or k==37:
        close=f'''
theorem field{k} : Field {k} p{k} :=
  shared cert{k} (by decide +kernel)
'''
    else:
        close=f'''
theorem field{k} : Field {k} p{k} :=
  common net{k}a (by decide +kernel)
'''
    if k>=35:
        base=maps(k)
        extra=ext_moduli(k,need)if need else [common(k)]
        lifts=[]
        for j in range(min(req),max(req)+1):
            x=req.get(j,1)
            if j in base and base[j][0]>=x:
                _,t,a,b=base[j]
                lifts.append(f'⟨0,{t},{a},{b}⟩')
            elif need and min(need)<=j<=max(need)and need.get(j,1)>=x:
                lifts.append(f'⟨1,1,{j},{j}⟩')
            else:raise ValueError((k,j,x,base.get(j),need))
        line=',\n  '.join(','.join(lifts[i:i+4])for i in range(0,len(lifts),4))
        out+=f'\nprivate def scale{k} : List Lift := [\n  {line}]\n'
        if k==37:
            fs=[]
            proofs='nil'
            for j,F in enumerate(extra):
                name=f'p{k}_{j}'
                fs.append(name)
                out+=f'''
private def {name} : Grid := change p{k} {F}

private theorem t{k}_{j} : Denominators {name} :=
  rebase (xs := scale{k}) (cons net35 (cons proofh{k}_{j} nil)) (by decide +kernel)
'''
            proofs='nil'
            for j in reversed(range(len(extra))):proofs=f'(cons t{k}_{j} {proofs})'
            out+=f'''
private def fields{k} : List Grid := [{','.join(fs)}]

private theorem cert{k} : Certified fields{k} := {proofs}
'''
        else:
            cert='(cons proofh%d_0 nil)'%k if need else 'nil'
            out+=f'''
private theorem net{k}a : Denominators p{k} :=
  rebase (xs := scale{k}) (cons net35 {cert}) (by decide +kernel)
'''
    out+=close+f'\n#print axioms field{k}\nend SunProfile\n'
    mod=f'SunSupport{k}'
    Path(mod+'.lean').write_text(out)
    return mod

def run():
    modules=[]
    for k in (17,19,20,21,22):
        extra=Path(f'needs{k}.json')
        if extra.is_file():construct(k,unpack(json.loads(extra.read_text())[str(k)]),{})
    for k,r in json.loads(Path('needs_by_length.json').read_text()).items():
        modules.append(construct(int(k),unpack(r),{}))
    for k,(r,_,need) in json.loads(Path('uppercases.json').read_text()).items():
        modules.append(construct(int(k),unpack(r),unpack(need)))
    Path('supportlist').write_text('\n'.join(modules)+'\n')
if __name__=='__main__':run()
