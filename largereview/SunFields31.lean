import SunRebase
import SunSectors31P01
import SunSectors31P02
import SunSectors31P03
import SunSectors31P04
import SunSectors31P05
import SunSectors31P06
import SunSectors31P07
import SunSectors31P08
import SunSectors31P09
import SunSectors31P10
import SunSectors31P11
import SunSectors31P12
import SunSectors31P13
import SunSectors31P14
import SunSectors31P15
import SunSectors31P16
import SunSectors31P17
import SunSectors31P18

/-! All dyadic denominators for length 31. -/

namespace SunProfile
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

theorem den_matrix31_0 : Denominators matrix31_0 :=
  ofTiles (by decide +kernel) (by decide +kernel) (join (join (join (join (join (one sector31_0_32) (one sector31_0_33)) (join (one sector31_0_34) (one sector31_0_35))) (join (join (one sector31_0_36) (one sector31_0_37)) (join (one sector31_0_38) (one sector31_0_39)))) (join (join (join (one sector31_0_40) (one sector31_0_41)) (join (one sector31_0_42) (one sector31_0_43))) (join (join (one sector31_0_44) (one sector31_0_45)) (join (one sector31_0_46) (one sector31_0_47))))) (join (join (join (join (one sector31_0_48) (one sector31_0_49)) (join (one sector31_0_50) (one sector31_0_51))) (join (join (one sector31_0_52) (one sector31_0_53)) (join (one sector31_0_54) (one sector31_0_55)))) (join (join (join (one sector31_0_56) (one sector31_0_57)) (join (one sector31_0_58) (one sector31_0_59))) (join (join (one sector31_0_60) (one sector31_0_61)) (join (one sector31_0_62) (one sector31_0_63))))))

theorem den_matrix31_1 : Denominators matrix31_1 :=
  ofTiles (by decide +kernel) (by decide +kernel) (join (join (join (join (join (one sector31_1_32) (one sector31_1_33)) (join (one sector31_1_34) (one sector31_1_35))) (join (join (one sector31_1_36) (one sector31_1_37)) (join (one sector31_1_38) (one sector31_1_39)))) (join (join (join (one sector31_1_40) (one sector31_1_41)) (join (one sector31_1_42) (one sector31_1_43))) (join (join (one sector31_1_44) (one sector31_1_45)) (join (one sector31_1_46) (one sector31_1_47))))) (join (join (join (join (one sector31_1_48) (one sector31_1_49)) (join (one sector31_1_50) (one sector31_1_51))) (join (join (one sector31_1_52) (one sector31_1_53)) (join (one sector31_1_54) (one sector31_1_55)))) (join (join (join (one sector31_1_56) (one sector31_1_57)) (join (one sector31_1_58) (one sector31_1_59))) (join (join (one sector31_1_60) (one sector31_1_61)) (join (one sector31_1_62) (one sector31_1_63))))))

theorem den_matrix31_2 : Denominators matrix31_2 :=
  ofTiles (by decide +kernel) (by decide +kernel) (join (join (join (join (join (one sector31_2_32) (one sector31_2_33)) (join (one sector31_2_34) (one sector31_2_35))) (join (join (one sector31_2_36) (one sector31_2_37)) (join (one sector31_2_38) (one sector31_2_39)))) (join (join (join (one sector31_2_40) (one sector31_2_41)) (join (one sector31_2_42) (one sector31_2_43))) (join (join (one sector31_2_44) (one sector31_2_45)) (join (one sector31_2_46) (one sector31_2_47))))) (join (join (join (join (one sector31_2_48) (one sector31_2_49)) (join (one sector31_2_50) (one sector31_2_51))) (join (join (one sector31_2_52) (one sector31_2_53)) (join (one sector31_2_54) (one sector31_2_55)))) (join (join (join (one sector31_2_56) (one sector31_2_57)) (join (one sector31_2_58) (one sector31_2_59))) (join (join (one sector31_2_60) (one sector31_2_61)) (join (one sector31_2_62) (one sector31_2_63))))))

theorem den_matrix31_3 : Denominators matrix31_3 :=
  ofTiles (by decide +kernel) (by decide +kernel) (join (join (join (join (join (one sector31_3_32) (one sector31_3_33)) (join (one sector31_3_34) (one sector31_3_35))) (join (join (one sector31_3_36) (one sector31_3_37)) (join (one sector31_3_38) (one sector31_3_39)))) (join (join (join (one sector31_3_40) (one sector31_3_41)) (join (one sector31_3_42) (one sector31_3_43))) (join (join (one sector31_3_44) (one sector31_3_45)) (join (one sector31_3_46) (one sector31_3_47))))) (join (join (join (join (one sector31_3_48) (one sector31_3_49)) (join (one sector31_3_50) (one sector31_3_51))) (join (join (one sector31_3_52) (one sector31_3_53)) (join (one sector31_3_54) (one sector31_3_55)))) (join (join (join (one sector31_3_56) (one sector31_3_57)) (join (one sector31_3_58) (one sector31_3_59))) (join (join (one sector31_3_60) (one sector31_3_61)) (join (one sector31_3_62) (one sector31_3_63))))))

theorem cert31 : Certified fields31 := (cons den_matrix31_0 (cons den_matrix31_1 (cons den_matrix31_2 (cons den_matrix31_3 nil))))

#print axioms SunProfile.cert31

end SunProfile
