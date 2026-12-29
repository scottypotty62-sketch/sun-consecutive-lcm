import SunRebase
import SunSectors26P01
import SunSectors26P02
import SunSectors26P03
import SunSectors26P04
import SunSectors26P05

/-! All dyadic denominators for length 26. -/

namespace SunProfile
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

theorem den_matrix26_0 : Denominators matrix26_0 :=
  ofTiles (by decide +kernel) (by decide +kernel) (join (join (join (one sector26_0_8) (one sector26_0_9)) (join (one sector26_0_10) (one sector26_0_11))) (join (join (one sector26_0_12) (one sector26_0_13)) (join (one sector26_0_14) (one sector26_0_15))))

theorem den_matrix26_1 : Denominators matrix26_1 :=
  ofTiles (by decide +kernel) (by decide +kernel) (join (join (join (one sector26_1_8) (one sector26_1_9)) (join (one sector26_1_10) (one sector26_1_11))) (join (join (one sector26_1_12) (one sector26_1_13)) (join (one sector26_1_14) (one sector26_1_15))))

theorem den_matrix26_2 : Denominators matrix26_2 :=
  ofTiles (by decide +kernel) (by decide +kernel) (join (join (join (one sector26_2_8) (one sector26_2_9)) (join (one sector26_2_10) (one sector26_2_11))) (join (join (one sector26_2_12) (one sector26_2_13)) (join (one sector26_2_14) (one sector26_2_15))))

theorem den_matrix26_3 : Denominators matrix26_3 :=
  ofTiles (by decide +kernel) (by decide +kernel) (join (join (join (one sector26_3_8) (one sector26_3_9)) (join (one sector26_3_10) (one sector26_3_11))) (join (join (one sector26_3_12) (one sector26_3_13)) (join (one sector26_3_14) (one sector26_3_15))))

theorem cert26 : Certified fields26 := (cons den_matrix26_0 (cons den_matrix26_1 (cons den_matrix26_2 (cons den_matrix26_3 nil))))

#print axioms SunProfile.cert26

end SunProfile
