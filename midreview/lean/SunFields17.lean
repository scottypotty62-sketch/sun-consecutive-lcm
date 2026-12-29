import SunRebase
import SunSectors17P01

/-! All dyadic denominators for length 17, profile 17. -/

namespace SunProfile
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

theorem den_matrix17_0 : Denominators matrix17_0 :=
  ofTiles (by decide +kernel) (by decide +kernel) (join (join (one sector17_0_4) (one sector17_0_5)) (join (one sector17_0_6) (one sector17_0_7)))

theorem den_matrix17_1 : Denominators matrix17_1 :=
  ofTiles (by decide +kernel) (by decide +kernel) (join (join (one sector17_1_4) (one sector17_1_5)) (join (one sector17_1_6) (one sector17_1_7)))

theorem den_matrix17_2 : Denominators matrix17_2 :=
  ofTiles (by decide +kernel) (by decide +kernel) (join (join (one sector17_2_4) (one sector17_2_5)) (join (one sector17_2_6) (one sector17_2_7)))

theorem cert17 : Certified fields17 := (cons den_matrix17_0 (cons den_matrix17_1 (cons den_matrix17_2 nil)))

#print axioms SunProfile.cert17

end SunProfile
