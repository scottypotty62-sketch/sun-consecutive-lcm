import SunFields18full
import SunRebase
import SunSectors18P01

/-! All dyadic denominators for length 18. -/

namespace SunProfile
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

theorem den_matrix18_0 : Denominators matrix18_0 :=
  ofTiles (by decide +kernel) (by decide +kernel) (join (join (one sector18_0_4) (one sector18_0_5)) (join (one sector18_0_6) (one sector18_0_7)))

theorem den_matrix18_1 : Denominators matrix18_1 :=
  ofTiles (by decide +kernel) (by decide +kernel) (join (join (one sector18_1_4) (one sector18_1_5)) (join (one sector18_1_6) (one sector18_1_7)))

theorem den_matrix18_2 : Denominators matrix18_2 :=
  ofTiles (by decide +kernel) (by decide +kernel) (join (join (one sector18_2_4) (one sector18_2_5)) (join (one sector18_2_6) (one sector18_2_7)))

theorem cert18 : Certified fields18 := (cons den_matrix18_0 (cons den_matrix18_1 (cons den_matrix18_2 nil)))

#print axioms SunProfile.cert18

end SunProfile
