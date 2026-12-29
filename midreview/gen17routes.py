"""Generate ordinary and single-restriction schedule certificates at length 17."""
import json
from pathlib import Path
from gen_rows import printable

plan=json.loads(Path('plan17.json').read_text())
cases=json.loads(Path('routes17.json').read_text())['17']
assert len(plan)==len(cases)
out='''import SunShiftSupport17
import Sun17Schedule
import SunSupport17

/-!
# Length 17, all starts

The direct starts use the single-restriction theorem. Each one has a
schedule for each possible location of the restricted site. The rerouted
starts pay for all primes and use the full-profile theorem.
-/
namespace SunCases
set_option maxHeartbeats 160000000
set_option maxRecDepth 24000

'''
final='''import SunConditional17
import SunChecks17
import SunChecks17weak

/-! Verified length-17 schedules with both terminal tables supplied. -/
namespace SunCases
'''
reuse={}
for i,T,W,P,l,q,D,weak in plan:
    e=cases[str(i)]
    assert e['start']==T-D and e['shape'][1]==P
    z='⟨'+','.join(map(str,e['shape']))+'⟩'
    def rowlist(xs):
        return '[\n    '+',\n    '.join(map(printable,xs))+']'
    if weak:
        assert len(e['variants'])==1+e['shape'][2]+e['shape'][4]
        body='[\n  '+',\n  '.join(map(rowlist,e['variants']))+']'
        typ='List (List SunGeo.Row)'
        claim=f'Weak 17 {W} {T} {P} {l} {q} {D}'
        ns='SunShift17'
        table='⟨SunPack.checked17weak,SunPack.checked17⟩'
    else:
        body=rowlist(e['rows'])
        typ='List SunGeo.Row'
        claim=f'High 17 {W} {T} {P} {l} {q} {D}'
        ns='SunAt17'
        table='SunPack.checked17'
    key=(z,body,l,q,T-D,weak)
    if key not in reuse:
        reuse[key]=i
        test=(f'SunShift17.tests z17_{i} SunShift17.grids17 {T-D} {l} {q} r17_{i}' if weak else
              f'SunAt17.test z17_{i} SunProfile.p17 r17_{i}')
        out+=f'''private def z17_{i} : SunSpacing.Pattern := {z}

private def r17_{i} : {typ} := {body}

private theorem check17_{i} : {test} = true :=
  by decide +kernel

'''
    j=reuse[key]
    arg='cases' if weak else 'xs'
    proof=(f'SunShift17.field17 (by decide +kernel) check17_{j}'if weak
           else f'SunProfile.field17 check17_{j} (by decide +kernel)')
    out+=f'''theorem route17_{i} (h : {ns}.Table) : Sun17Criterion.{claim} :=
  {ns}.lower (z := z17_{j}) ({arg} := r17_{j}) h rfl (by decide +kernel)
    {proof}
#print axioms route17_{i}

'''
    final+=f'''
theorem case17_{i} : Sun17Criterion.{claim} := route17_{i} {table}
#print axioms case17_{i}
'''
Path('SunConditional17.lean').write_text(out+'end SunCases\n')
Path('SunRoute17.lean').write_text(final+'end SunCases\n')
