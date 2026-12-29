from gen_data import params
from pathlib import Path
from collections import defaultdict

def combined(labels):
    n=len(labels)
    if n==1:return labels[0]
    m=n//2
    return f"(stitch {combined(labels[:m])} {combined(labels[m:])})"
def section(k,i,start,stop,stride):
    name=f'SunCheck{k}Part{i:02}'
    src='''import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
'''
    names=[]
    for S in range(start,stop,stride):
        n=min(stride,stop-S)
        label=f'line{k}_{S}'
        src+=f'private theorem {label} : batch plan{k} {S} {n} = true := by decide +kernel\n'
        names.append(f'(ofBatch {label})')
    label=f'check{k}_{i}'
    src+=f'\ntheorem {label} : RangeOK plan{k} {start} {stop} :=\n  {combined(names)}\n'
    src+=f'\n#print axioms SunPack.{label}\nend SunPack\n'
    Path(name+'.lean').write_text(src)
    return name,label

def generate(k,size,stride):
    L,U,*_=params[k]
    modules=[];theorems=[]
    for i,S in enumerate(range(2*L,L+U+2,size),1):
        name,label=section(k,i,S,min(S+size,L+U+2),stride)
        modules.append(name);theorems.append(label)
    name=f'SunChecks{k}'
    text=''.join(f'import {m}\n'for m in modules)
    text+='\nnamespace SunPack\n'
    text+=f'\ntheorem checked{k} : RangeOK plan{k} {2*L} {L+U+2} :=\n  {combined(theorems)}\n'
    text+=f'\n#print axioms SunPack.checked{k}\nend SunPack\n'
    Path(name+'.lean').write_text(text)
    Path(f'list{k}').write_text('\n'.join(modules+[name])+'\n')
if __name__=='__main__':
    for k in params:generate(k,48,4)
