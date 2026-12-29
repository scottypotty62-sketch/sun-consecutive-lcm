import SunRebase
import SunSectors22P01

/-! All dyadic denominators for length 22. -/

namespace SunProfile
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

theorem den_matrix22_0 : Denominators matrix22_0 :=
  ofTiles (by decide +kernel) (by decide +kernel) (join (join (one sector22_0_4) (one sector22_0_5)) (join (one sector22_0_6) (one sector22_0_7)))

theorem den_matrix22_1 : Denominators matrix22_1 :=
  ofTiles (by decide +kernel) (by decide +kernel) (join (join (one sector22_1_4) (one sector22_1_5)) (join (one sector22_1_6) (one sector22_1_7)))

theorem den_matrix22_2 : Denominators matrix22_2 :=
  ofTiles (by decide +kernel) (by decide +kernel) (join (join (one sector22_2_4) (one sector22_2_5)) (join (one sector22_2_6) (one sector22_2_7)))

theorem cert22 : Certified fields22 := (cons den_matrix22_0 (cons den_matrix22_1 (cons den_matrix22_2 nil)))

#print axioms SunProfile.cert22

end SunProfile
