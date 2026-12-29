from pathlib import Path
from uppers import unpack,grid
from enumerate import common
import json
p=json.loads(Path('needs17.json').read_text())
a,b=unpack(p['17weak']),unpack(p['17'])
G=common(17)
s=f'''import Sun17Core
import SunFields17weak
import SunFields17

/-! The full and single-restriction profiles available at length 17. -/

namespace SunShift17
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

def grids17 : Grids :=
  ⟨{grid(G//13,a)},
   {grid(G,b)}⟩

theorem field17 : Cert 17 grids17 := by
  intro weak
  cases weak
  · exact shared17 SunProfile.cert17 (by decide +kernel)
  · exact shared17 SunProfile.cert17weak (by decide +kernel)

#print axioms field17
end SunShift17
'''
Path('SunShiftSupport17.lean').write_text(s)
