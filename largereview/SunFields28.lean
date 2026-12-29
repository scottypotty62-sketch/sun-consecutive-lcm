import SunRebase
import SunSectors28P01
import SunSectors28P02

/-! All dyadic denominators for length 28. -/

namespace SunProfile
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

theorem den_matrix28_0 : Denominators matrix28_0 :=
  ofTiles (by decide +kernel) (by decide +kernel) (join (join (join (join (one sector28_0_16) (one sector28_0_17)) (join (one sector28_0_18) (one sector28_0_19))) (join (join (one sector28_0_20) (one sector28_0_21)) (join (one sector28_0_22) (one sector28_0_23)))) (join (join (join (one sector28_0_24) (one sector28_0_25)) (join (one sector28_0_26) (one sector28_0_27))) (join (join (one sector28_0_28) (one sector28_0_29)) (join (one sector28_0_30) (one sector28_0_31)))))

theorem cert28 : Certified fields28 := (cons den_matrix28_0 nil)

#print axioms SunProfile.cert28

end SunProfile
