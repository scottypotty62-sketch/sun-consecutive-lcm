import SunRebase
import SunSectors29P01
import SunSectors29P02
import SunSectors29P03
import SunSectors29P04
import SunSectors29P05
import SunSectors29P06
import SunSectors29P07
import SunSectors29P08

/-! All dyadic denominators for length 29. -/

namespace SunProfile
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

theorem den_matrix29_0 : Denominators matrix29_0 :=
  ofTiles (by decide +kernel) (by decide +kernel) (join (join (join (join (one sector29_0_16) (one sector29_0_17)) (join (one sector29_0_18) (one sector29_0_19))) (join (join (one sector29_0_20) (one sector29_0_21)) (join (one sector29_0_22) (one sector29_0_23)))) (join (join (join (one sector29_0_24) (one sector29_0_25)) (join (one sector29_0_26) (one sector29_0_27))) (join (join (one sector29_0_28) (one sector29_0_29)) (join (one sector29_0_30) (one sector29_0_31)))))

theorem den_matrix29_1 : Denominators matrix29_1 :=
  ofTiles (by decide +kernel) (by decide +kernel) (join (join (join (join (one sector29_1_16) (one sector29_1_17)) (join (one sector29_1_18) (one sector29_1_19))) (join (join (one sector29_1_20) (one sector29_1_21)) (join (one sector29_1_22) (one sector29_1_23)))) (join (join (join (one sector29_1_24) (one sector29_1_25)) (join (one sector29_1_26) (one sector29_1_27))) (join (join (one sector29_1_28) (one sector29_1_29)) (join (one sector29_1_30) (one sector29_1_31)))))

theorem den_matrix29_2 : Denominators matrix29_2 :=
  ofTiles (by decide +kernel) (by decide +kernel) (join (join (join (join (one sector29_2_16) (one sector29_2_17)) (join (one sector29_2_18) (one sector29_2_19))) (join (join (one sector29_2_20) (one sector29_2_21)) (join (one sector29_2_22) (one sector29_2_23)))) (join (join (join (one sector29_2_24) (one sector29_2_25)) (join (one sector29_2_26) (one sector29_2_27))) (join (join (one sector29_2_28) (one sector29_2_29)) (join (one sector29_2_30) (one sector29_2_31)))))

theorem den_matrix29_3 : Denominators matrix29_3 :=
  ofTiles (by decide +kernel) (by decide +kernel) (join (join (join (join (one sector29_3_16) (one sector29_3_17)) (join (one sector29_3_18) (one sector29_3_19))) (join (join (one sector29_3_20) (one sector29_3_21)) (join (one sector29_3_22) (one sector29_3_23)))) (join (join (join (one sector29_3_24) (one sector29_3_25)) (join (one sector29_3_26) (one sector29_3_27))) (join (join (one sector29_3_28) (one sector29_3_29)) (join (one sector29_3_30) (one sector29_3_31)))))

theorem cert29 : Certified fields29 := (cons den_matrix29_0 (cons den_matrix29_1 (cons den_matrix29_2 (cons den_matrix29_3 nil))))

#print axioms SunProfile.cert29

end SunProfile
