import SunRebase
import SunSectors20P01

/-! All dyadic denominators for length 20. -/

namespace SunProfile
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

theorem den_matrix20_0 : Denominators matrix20_0 :=
  ofTiles (by decide +kernel) (by decide +kernel) (join (join (one sector20_0_4) (one sector20_0_5)) (join (one sector20_0_6) (one sector20_0_7)))

theorem den_matrix20_1 : Denominators matrix20_1 :=
  ofTiles (by decide +kernel) (by decide +kernel) (join (join (one sector20_1_4) (one sector20_1_5)) (join (one sector20_1_6) (one sector20_1_7)))

theorem cert20 : Certified fields20 := (cons den_matrix20_0 (cons den_matrix20_1 nil))

#print axioms SunProfile.cert20

end SunProfile
