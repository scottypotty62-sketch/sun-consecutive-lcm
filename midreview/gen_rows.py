"""Convert exact rational witnesses into Lean route checks."""
from pathlib import Path
import json

def printable(row):
    return '⟨⟨'+','.join(row[:3])+'⟩,'+','.join(row[3:])+'⟩'

def emit(k,data):
    out=f'''import SunThreshold
import SunSupport{k}

/-! Explicit affine routes for length {k}. -/

namespace SunCases
set_option maxHeartbeats 60000000
set_option maxRecDepth 16000

'''
    for m,u in sorted((int(m),v) for m,v in data.items()):
        name=f'{k}_{m}'
        P=u['shape'][1]
        S=u['start']
        shape='⟨'+','.join(map(str,u['shape']))+'⟩'
        body=',\n  '.join(map(printable,u['rows']))
        out+=f'''private def z{name} : SunSpacing.Pattern := {shape}

private def r{name} : List SunGeo.Row := [
  {body}]

private theorem check{name} : SunGeo.test z{name} SunProfile.p{k} r{name} = true :=
  by decide +kernel

'''
        if k<33:
            out+=f'''theorem case{name} : SunCriterion.Local {k} {m} {S} {P} :=
  SunGeo.lower (z := z{name}) (xs := r{name}) rfl (by decide +kernel)
    SunProfile.field{k} check{name} (by decide +kernel)
#print axioms case{name}

'''
        else:
            out+=f'''private theorem case{name} : SunGeo.Single {k} {m} :=
  SunGeo.single (z := z{name}) (xs := r{name}) rfl (by decide +kernel)
    SunProfile.field{k} check{name} (by decide +kernel)

'''
    if k>=33:
        assert sorted(map(int,data))==list(range(1,len(data)+1))
        refs='\n'.join(f'  · exact case{k}_{j}'for j in range(1,len(data)+1))
        out+=f'''theorem at{k} : SunExact.BlockAt {k} := by
  apply SunGeo.upper (by decide +kernel) (by decide +kernel)
  intro m lo hi
  change m ≤ {len(data)} at hi
  interval_cases m
{refs}

#print axioms at{k}
'''
    module=f'SunRoute{k}'
    Path(f'{module}.lean').write_text(out+'end SunCases\n')
    return module

def all_upper():
    out=''.join(f'import SunRoute{k}\n' for k in range(33,50))
    out+='''
/-! The intermediate upper range, with all numerical inputs discharged. -/

namespace SunCases
set_option maxHeartbeats 3000000

theorem upper {k : ℕ} (lo : 33 ≤ k) (hi : k ≤ 49) : SunExact.BlockAt k := by
  interval_cases k
'''
    out+=''.join(f'  · exact at{k}\n'for k in range(33,50))
    Path('SunRangeUpper.lean').write_text(out+'\n#print axioms upper\nend SunCases\n')

def extra(k):
    emit(k,json.loads(Path(f'routes{k}.json').read_text())[str(k)])
    p=Path(f'SunRoute{k}.lean')
    s=p.read_text().replace('SunThreshold',f'Sun{k}Schedule')
    s=s.replace('SunCriterion.Local',f'Sun{k}Criterion.Local')
    s=s.replace('SunGeo.test ',f'SunAt{k}.test ').replace('SunGeo.lower',f'SunAt{k}.lower')
    if k==19:
        plan=json.loads(Path('plan19.json').read_text())
        for i,T,W,P,lam,twiceQ in plan:
            orig=f'Sun19Criterion.Local 19 {i} {T} {P} :='
            replacement=f'Sun19Criterion.Local 19 {W} {T} {P} {lam} {twiceQ} :='
            assert orig in s
            s=s.replace(orig,replacement)
    if k in (19,20):
        import re
        entry=re.findall(r'theorem case(\S+) : (Sun'+str(k)+r'Criterion.Local .+?) :=',s)
        a=s.replace('theorem case','theorem route').replace('#print axioms case','#print axioms route')
        a=a.replace(f' : Sun{k}Criterion.Local',f' (h : SunAt{k}.Table) : Sun{k}Criterion.Local')
        a=a.replace(') rfl (by decide +kernel)',') h rfl (by decide +kernel)')
        Path(f'SunConditional{k}.lean').write_text(a)
        s=f'import SunConditional{k}\nimport SunChecks{k}\n\nnamespace SunCases\n'
        for name,statement in entry:
            s+=f'\ntheorem case{name} : {statement} := route{name} SunPack.checked{k}\n#print axioms case{name}\n'
        s+='end SunCases\n'
    p.write_text(s)

def run():
    routes=json.loads(Path('routes.json').read_text())
    modules=[emit(int(k),v)for k,v in routes.items()]
    for k in (19,20,21,22):
        if Path(f'routes{k}.json').is_file():extra(k)
    all_upper()
    Path('routelist').write_text('\n'.join(modules+['SunRangeUpper'])+'\n')
if __name__=='__main__':run()
