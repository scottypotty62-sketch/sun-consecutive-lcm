import SunRebase
import SunSectors27P01
import SunSectors27P02

/-! All dyadic denominators for length 27. -/

namespace SunProfile
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

theorem den_matrix27_0 : Denominators matrix27_0 :=
  ofTiles (by decide +kernel) (by decide +kernel) (join (join (join (join (one sector27_0_16) (one sector27_0_17)) (join (one sector27_0_18) (one sector27_0_19))) (join (join (one sector27_0_20) (one sector27_0_21)) (join (one sector27_0_22) (one sector27_0_23)))) (join (join (join (one sector27_0_24) (one sector27_0_25)) (join (one sector27_0_26) (one sector27_0_27))) (join (join (one sector27_0_28) (one sector27_0_29)) (join (one sector27_0_30) (one sector27_0_31)))))

theorem cert27 : Certified fields27 := (cons den_matrix27_0 nil)

#print axioms SunProfile.cert27

end SunProfile
