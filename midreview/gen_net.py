from pathlib import Path
import sys
def join(labels):
    if len(labels)==1:return labels[0]
    n=len(labels)//2
    return f'(join {join(labels[:n])} {join(labels[n:])})'
def generate(k,step):
    data=Path(f'profile{k}.code').read_text().splitlines()
    F,H,W,a,b,packed=data[0].split()
    start=1<<int(W)
    base=f'SunGrid{k}'
    Path(f'{base}.lean').write_text(f'''import SunProfileJoin

/-! Denominators at the dyadic levels for the common modulus at length {k}. -/

namespace SunProfile

def g{k} : Grid := ⟨{F},{H},{W},{a},{b},{packed}⟩

end SunProfile
''')
    parts=[];lemmas=[]
    for j,s in enumerate(range(start,2*start,step),1):
        end=min(s+step,2*start)
        text=f'''import {base}

/-! Kernel certificates for angular sectors {s} through {end-1}. -/

namespace SunProfile
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

'''
        labels=[]
        for i in range(s,end):
            code=data[i+1-start].split()[1]
            label=f'tile{k}_{i}'
            labels.append(label)
            text+=f'private theorem {label} : tile g{k} {i} {code} = true := by decide +kernel\n'
        lemma=f'arc{k}_{j}'
        part=f'{base}Part{j:02}'
        lemmas.append(lemma)
        parts.append(part)
        expr=join([f'(one {x})'for x in labels])
        text+=f'\ntheorem {lemma} : Tiles g{k} {s} {end} :=\n  {expr}\n\n#print axioms SunProfile.{lemma}\nend SunProfile\n'
        Path(f'{part}.lean').write_text(text)
    combiner=f'SunArcs{k}'
    text=''.join(f'import {name}\n'for name in parts)
    text+=f'\nnamespace SunProfile\n\ntheorem arcs{k} : Tiles g{k} {start} {2*start} :=\n  {join(lemmas)}\n\n#print axioms SunProfile.arcs{k}\nend SunProfile\n'
    Path(f'{combiner}.lean').write_text(text)
    Path(f'netlist{k}').write_text('\n'.join([base]+parts+[combiner])+'\n')
if __name__=='__main__':generate(int(sys.argv[1]),int(sys.argv[2]) if len(sys.argv)>2 else 12)
