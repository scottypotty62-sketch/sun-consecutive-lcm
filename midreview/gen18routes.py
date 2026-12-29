"""Translate the length-18 adaptive schedule witnesses to Lean."""
from pathlib import Path
from gen_rows import printable
import json
cases=json.loads(Path('routes18.json').read_text())['18']
plan=json.loads(Path('plan18.json').read_text())
assert len(cases)==len(plan)
s='''import SunSupport18

/-!
# Every possible location of the restricted site

For each initial job, the first list of rows is used if the final
four positions may contain a multiple of 17. The remaining lists
handle the possible ordinary moves containing this multiple.
-/

namespace SunCases
open SunAt18
set_option maxHeartbeats 180000000
set_option maxRecDepth 24000

'''
t='''import SunConditional18
import SunChecks18
import SunChecks19

/-! Length 18 local schedules with both endgames discharged. -/

namespace SunCases
'''
for i,T,W,P,lam,twiceQ,D in plan:
    entry=cases[str(i)]
    shape=entry['shape']
    assert shape[1]==P and T-D==entry['start']
    variants=entry['variants']
    assert len(variants)==shape[2]+shape[4]+1
    z='⟨'+','.join(map(str,shape))+'⟩'
    rows=',\n  '.join('[\n    '+',\n    '.join(map(printable,v))+']'for v in variants)
    h=f'High 18 {W} {T} {P} {lam} {twiceQ} {D}'
    s+=f'''private def z18_{i} : SunSpacing.Pattern := {z}

private def r18_{i} : List (List SunGeo.Row) := [
  {rows}]

private theorem check18_{i} : tests z18_{i} grids18 {T-D} {lam} {twiceQ} r18_{i} = true :=
  by decide +kernel

theorem route18_{i} (h : SunAt18.Table) : Sun18Criterion.{h} :=
  SunAt18.lower (z := z18_{i}) (cases := r18_{i}) h rfl (by decide +kernel)
    field18 (by decide +kernel) check18_{i}
#print axioms route18_{i}

'''
    t+=f'''
theorem case18_{i} : Sun18Criterion.{h} :=
  route18_{i} ⟨SunPack.checked18,SunPack.checked19⟩
#print axioms case18_{i}
'''
Path('SunConditional18.lean').write_text(s+'end SunCases\n')
Path('SunRoute18.lean').write_text(t+'end SunCases\n')
