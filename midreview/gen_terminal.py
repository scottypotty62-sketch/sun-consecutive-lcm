"""Emit optional four-site certificates below the original range."""
from pathlib import Path
from gen_data import params,emit
from gen_checks import generate
import sys

def terminal(k,L,U,J,D0,Dmax,stride,size):
    params[k]=(L,U,J,2,Dmax,(U-L-2)*D0)
    # Each coefficient is bounded by the larger of the two realized
    # subtotals t and S-t. Their midpoint is S/2. This keeps the mask
    # small even when the maximum virtual pair total is much larger.
    budget=(U-L-2)*D0
    def upper(S):
        radius=min(Dmax,budget//max(1,S-2*L-4))
        return (S+1)//2+radius//2+J*radius
    N=1+max(upper(S)for S in range(2*L,L+U+2))
    assert N<=4096
    print('terminal',k,'mask length',N,'count',U-L+2)
    mask=f'SunMasks{k}'
    Path(mask+'.lean').write_text(f'''import SunKernel

/-! Packed mask for the terminal divisor check at length {k}. -/

namespace SunPack

'''+emit(k,N)+'\nend SunPack\n')
    good=f'SunGood{k}'
    Path(good+'.lean').write_text(f'''import {mask}
import SunGood

/-! Exact kernel verification of the additional divisor mask. -/

namespace SunPack
set_option maxRecDepth 20000
set_option maxHeartbeats 30000000

theorem good{k} : Good plan{k} := ofMaskCheck (by decide +kernel)
#print axioms good{k}
end SunPack
''')
    generate(k,size,stride)
    modules=Path(f'list{k}').read_text().split()
    for m in modules:
        p=Path(m+'.lean')
        p.write_text(p.read_text().replace('import SunMasks\n',f'import {mask}\n'))
    Path(f'termlist{k}').write_text('\n'.join([mask,good]+modules)+'\n')

def cut20():
    from gen_checks import combined
    labels=[]
    for i in range(1,99):
        labels.append(f'check20_{i}')
        if i<=30:continue
        p=Path(f'SunCheck20Part{i:02}.lean')
        s=p.read_text().replace('import SunMasks20','import SunThin20').replace('plan20','thin20')
        p.write_text(s)
    p=Path('SunChecks20.lean')
    t=p.read_text().split('theorem checked20')[0]
    t+='theorem checked20 : RangeOK plan20 240 1440 ∧ RangeOK thin20 1440 4122 :=\n'
    t+=f'  ⟨{combined(labels[:30])},\n   {combined(labels[30:])}⟩\n'
    p.write_text(t+'\n#print axioms SunPack.checked20\nend SunPack\n')
    p=Path('termlist20')
    p.write_text(p.read_text().replace('SunGood20\n','SunGood20\nSunThin20\n'))

if __name__=='__main__':
    k=int(sys.argv[1])
    if k==20:terminal(k,120,4000,18,8,18,4,40);cut20()
    elif k==19:terminal(k,128,3300,37,4,17,3,36)
    elif k==18:terminal(k,128,1660,27,4,16,4,48)
    elif k==17:
        terminal(17,128,1450,24,4,15,4,48)
        terminal("17weak",128,745,24,4,15,4,48)
    else:raise ValueError(k)
