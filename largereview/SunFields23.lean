import SunRebase
import SunSectors23P01
import SunSectors23P02

/-! All dyadic denominators for length 23. -/

namespace SunProfile
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

theorem den_matrix23_0 : Denominators matrix23_0 :=
  ofTiles (by decide +kernel) (by decide +kernel) (join (join (one sector23_0_4) (one sector23_0_5)) (join (one sector23_0_6) (one sector23_0_7)))

theorem den_matrix23_1 : Denominators matrix23_1 :=
  ofTiles (by decide +kernel) (by decide +kernel) (join (join (one sector23_1_4) (one sector23_1_5)) (join (one sector23_1_6) (one sector23_1_7)))

theorem den_matrix23_2 : Denominators matrix23_2 :=
  ofTiles (by decide +kernel) (by decide +kernel) (join (join (one sector23_2_4) (one sector23_2_5)) (join (one sector23_2_6) (one sector23_2_7)))

theorem den_matrix23_3 : Denominators matrix23_3 :=
  ofTiles (by decide +kernel) (by decide +kernel) (join (join (one sector23_3_4) (one sector23_3_5)) (join (one sector23_3_6) (one sector23_3_7)))

theorem den_matrix23_4 : Denominators matrix23_4 :=
  ofTiles (by decide +kernel) (by decide +kernel) (join (join (one sector23_4_4) (one sector23_4_5)) (join (one sector23_4_6) (one sector23_4_7)))

theorem cert23 : Certified fields23 := (cons den_matrix23_0 (cons den_matrix23_1 (cons den_matrix23_2 (cons den_matrix23_3 (cons den_matrix23_4 nil)))))

#print axioms SunProfile.cert23

end SunProfile
