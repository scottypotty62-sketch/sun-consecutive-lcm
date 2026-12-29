import SunRebase
import SunSectors18fullP01

/-! All dyadic denominators for length 18. -/

namespace SunProfile
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

theorem den_matrix18_full0 : Denominators matrix18_full0 :=
  ofTiles (by decide +kernel) (by decide +kernel) (join (join (one sector18_full0_4) (one sector18_full0_5)) (join (one sector18_full0_6) (one sector18_full0_7)))

theorem cert18full : Certified fields18full := (cons den_matrix18_full0 nil)

#print axioms SunProfile.cert18full

end SunProfile
