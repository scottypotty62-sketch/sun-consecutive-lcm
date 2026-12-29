import SunRebase
import SunSectors21P01

/-! All dyadic denominators for length 21. -/

namespace SunProfile
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

theorem den_matrix21_0 : Denominators matrix21_0 :=
  ofTiles (by decide +kernel) (by decide +kernel) (join (join (one sector21_0_4) (one sector21_0_5)) (join (one sector21_0_6) (one sector21_0_7)))

theorem cert21 : Certified fields21 := (cons den_matrix21_0 nil)

#print axioms SunProfile.cert21

end SunProfile
