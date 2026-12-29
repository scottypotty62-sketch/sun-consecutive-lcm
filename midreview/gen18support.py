from pathlib import Path
from uppers import unpack,grid
from enumerate import common
import json
p=json.loads(Path('needs18.json').read_text())
a,b=unpack(p['18']),unpack(p['18full'])
G=common(18)
s=f'''import Sun18Core
import SunFields18
import SunFields18full

/-! The two certified profiles available at length eighteen. -/

namespace SunAt18
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

def grids18 : Grids :=
  ⟨{grid(G//17,a)},
   {grid(G,b)}⟩

theorem field18 : Cert 18 grids18 := by
  intro weak
  cases weak
  · exact shared18 SunProfile.cert18full (by decide +kernel)
  · exact shared18 SunProfile.cert18 (by decide +kernel)

#print axioms field18
end SunAt18
'''
Path('SunSupport18.lean').write_text(s)
