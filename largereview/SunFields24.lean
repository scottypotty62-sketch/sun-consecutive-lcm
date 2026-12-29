import SunRebase
import SunSectors24P01
import SunSectors24P02

/-! All dyadic denominators for length 24. -/

namespace SunProfile
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

theorem den_matrix24_0 : Denominators matrix24_0 :=
  ofTiles (by decide +kernel) (by decide +kernel) (join (join (join (one sector24_0_8) (one sector24_0_9)) (join (one sector24_0_10) (one sector24_0_11))) (join (join (one sector24_0_12) (one sector24_0_13)) (join (one sector24_0_14) (one sector24_0_15))))

theorem den_matrix24_1 : Denominators matrix24_1 :=
  ofTiles (by decide +kernel) (by decide +kernel) (join (join (join (one sector24_1_8) (one sector24_1_9)) (join (one sector24_1_10) (one sector24_1_11))) (join (join (one sector24_1_12) (one sector24_1_13)) (join (one sector24_1_14) (one sector24_1_15))))

theorem cert24 : Certified fields24 := (cons den_matrix24_0 (cons den_matrix24_1 nil))

#print axioms SunProfile.cert24

end SunProfile
