import SunWalk16G01
import SunWalk16G02
import SunWalk16G03
import SunWalk16G04
import SunWalk16G05
import SunWalk16G06
import SunWalk16G07
import SunWalk16G08
import SunWalk16G09
import SunWalk16G10
import SunWalk16G11
import SunWalk16G12
import SunWalk16G13
import SunWalk16G14
import SunWalk16G15
import SunWalk16G16
import SunWalk16G17
import SunWalk16G18
import SunWalk16G19

namespace SunBands
open SunRows
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000
set_option Elab.async false

/- Every step and junction is checked. The local hypotheses are explicit. -/
theorem cover16 (rows : Premises16) : Cover 16 := by
  have h := certified16 rows
  exact finish (by decide) (connect (connect (connect (connect (walk16_1 h) (walk16_2 h)) (connect (walk16_3 h) (walk16_4 h))) (connect (connect (walk16_5 h) (walk16_6 h)) (connect (walk16_7 h) (connect (walk16_8 h) (walk16_9 h))))) (connect (connect (connect (walk16_10 h) (walk16_11 h)) (connect (walk16_12 h) (connect (walk16_13 h) (walk16_14 h)))) (connect (connect (walk16_15 h) (walk16_16 h)) (connect (walk16_17 h) (connect (walk16_18 h) (walk16_19 h))))))

#print axioms cover16

end SunBands
