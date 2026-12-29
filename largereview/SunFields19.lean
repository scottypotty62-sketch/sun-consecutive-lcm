import SunRebase
import SunSectors19P01

/-! All dyadic denominators for length 19. -/

namespace SunProfile
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

theorem den_matrix19_0 : Denominators matrix19_0 :=
  ofTiles (by decide +kernel) (by decide +kernel) (join (join (one sector19_0_4) (one sector19_0_5)) (join (one sector19_0_6) (one sector19_0_7)))

theorem den_matrix19_1 : Denominators matrix19_1 :=
  ofTiles (by decide +kernel) (by decide +kernel) (join (join (one sector19_1_4) (one sector19_1_5)) (join (one sector19_1_6) (one sector19_1_7)))

theorem cert19 : Certified fields19 := (cons den_matrix19_0 (cons den_matrix19_1 nil))

#print axioms SunProfile.cert19

end SunProfile
