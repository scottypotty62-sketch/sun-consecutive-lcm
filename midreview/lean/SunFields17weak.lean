import SunRebase
import SunSectors17weakP01

/-! All dyadic denominators for length 17, profile 17weak. -/

namespace SunProfile
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

theorem den_matrix17weak_0 : Denominators matrix17weak_0 :=
  ofTiles (by decide +kernel) (by decide +kernel) (join (join (one sector17weak_0_4) (one sector17weak_0_5)) (join (one sector17weak_0_6) (one sector17weak_0_7)))

theorem den_matrix17weak_1 : Denominators matrix17weak_1 :=
  ofTiles (by decide +kernel) (by decide +kernel) (join (join (one sector17weak_1_4) (one sector17weak_1_5)) (join (one sector17weak_1_6) (one sector17weak_1_7)))

theorem den_matrix17weak_2 : Denominators matrix17weak_2 :=
  ofTiles (by decide +kernel) (by decide +kernel) (join (join (one sector17weak_2_4) (one sector17weak_2_5)) (join (one sector17weak_2_6) (one sector17weak_2_7)))

theorem den_matrix17weak_3 : Denominators matrix17weak_3 :=
  ofTiles (by decide +kernel) (by decide +kernel) (join (join (one sector17weak_3_4) (one sector17weak_3_5)) (join (one sector17weak_3_6) (one sector17weak_3_7)))

theorem den_matrix17weak_4 : Denominators matrix17weak_4 :=
  ofTiles (by decide +kernel) (by decide +kernel) (join (join (one sector17weak_4_4) (one sector17weak_4_5)) (join (one sector17weak_4_6) (one sector17weak_4_7)))

theorem den_matrix17weak_5 : Denominators matrix17weak_5 :=
  ofTiles (by decide +kernel) (by decide +kernel) (join (join (one sector17weak_5_4) (one sector17weak_5_5)) (join (one sector17weak_5_6) (one sector17weak_5_7)))

theorem cert17weak : Certified fields17weak := (cons den_matrix17weak_0 (cons den_matrix17weak_1 (cons den_matrix17weak_2 (cons den_matrix17weak_3 (cons den_matrix17weak_4 (cons den_matrix17weak_5 nil))))))

#print axioms SunProfile.cert17weak

end SunProfile
