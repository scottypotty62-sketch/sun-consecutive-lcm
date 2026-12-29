import SunRebase
import SunSectors30P01
import SunSectors30P02
import SunSectors30P03
import SunSectors30P04
import SunSectors30P05
import SunSectors30P06
import SunSectors30P07
import SunSectors30P08

/-! All dyadic denominators for length 30. -/

namespace SunProfile
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

theorem den_matrix30_0 : Denominators matrix30_0 :=
  ofTiles (by decide +kernel) (by decide +kernel) (join (join (join (join (join (one sector30_0_32) (one sector30_0_33)) (join (one sector30_0_34) (one sector30_0_35))) (join (join (one sector30_0_36) (one sector30_0_37)) (join (one sector30_0_38) (one sector30_0_39)))) (join (join (join (one sector30_0_40) (one sector30_0_41)) (join (one sector30_0_42) (one sector30_0_43))) (join (join (one sector30_0_44) (one sector30_0_45)) (join (one sector30_0_46) (one sector30_0_47))))) (join (join (join (join (one sector30_0_48) (one sector30_0_49)) (join (one sector30_0_50) (one sector30_0_51))) (join (join (one sector30_0_52) (one sector30_0_53)) (join (one sector30_0_54) (one sector30_0_55)))) (join (join (join (one sector30_0_56) (one sector30_0_57)) (join (one sector30_0_58) (one sector30_0_59))) (join (join (one sector30_0_60) (one sector30_0_61)) (join (one sector30_0_62) (one sector30_0_63))))))

theorem den_matrix30_1 : Denominators matrix30_1 :=
  ofTiles (by decide +kernel) (by decide +kernel) (join (join (join (join (join (one sector30_1_32) (one sector30_1_33)) (join (one sector30_1_34) (one sector30_1_35))) (join (join (one sector30_1_36) (one sector30_1_37)) (join (one sector30_1_38) (one sector30_1_39)))) (join (join (join (one sector30_1_40) (one sector30_1_41)) (join (one sector30_1_42) (one sector30_1_43))) (join (join (one sector30_1_44) (one sector30_1_45)) (join (one sector30_1_46) (one sector30_1_47))))) (join (join (join (join (one sector30_1_48) (one sector30_1_49)) (join (one sector30_1_50) (one sector30_1_51))) (join (join (one sector30_1_52) (one sector30_1_53)) (join (one sector30_1_54) (one sector30_1_55)))) (join (join (join (one sector30_1_56) (one sector30_1_57)) (join (one sector30_1_58) (one sector30_1_59))) (join (join (one sector30_1_60) (one sector30_1_61)) (join (one sector30_1_62) (one sector30_1_63))))))

theorem cert30 : Certified fields30 := (cons den_matrix30_0 (cons den_matrix30_1 nil))

#print axioms SunProfile.cert30

end SunProfile
