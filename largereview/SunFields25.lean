import SunRebase
import SunSectors25P01
import SunSectors25P02

/-! All dyadic denominators for length 25. -/

namespace SunProfile
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

theorem den_matrix25_0 : Denominators matrix25_0 :=
  ofTiles (by decide +kernel) (by decide +kernel) (join (join (join (one sector25_0_8) (one sector25_0_9)) (join (one sector25_0_10) (one sector25_0_11))) (join (join (one sector25_0_12) (one sector25_0_13)) (join (one sector25_0_14) (one sector25_0_15))))

theorem den_matrix25_1 : Denominators matrix25_1 :=
  ofTiles (by decide +kernel) (by decide +kernel) (join (join (join (one sector25_1_8) (one sector25_1_9)) (join (one sector25_1_10) (one sector25_1_11))) (join (join (one sector25_1_12) (one sector25_1_13)) (join (one sector25_1_14) (one sector25_1_15))))

theorem cert25 : Certified fields25 := (cons den_matrix25_0 (cons den_matrix25_1 nil))

#print axioms SunProfile.cert25

end SunProfile
