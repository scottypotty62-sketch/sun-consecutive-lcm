import SunRebase
import SunSectors32P01
import SunSectors32P02
import SunSectors32P03
import SunSectors32P04
import SunSectors32P05
import SunSectors32P06
import SunSectors32P07
import SunSectors32P08
import SunSectors32P09
import SunSectors32P10
import SunSectors32P11
import SunSectors32P12
import SunSectors32P13
import SunSectors32P14
import SunSectors32P15
import SunSectors32P16

/-! All dyadic denominators for length 32. -/

namespace SunProfile
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

theorem den_matrix32_0 : Denominators matrix32_0 :=
  ofTiles (by decide +kernel) (by decide +kernel) (join (join (join (join (join (join (one sector32_0_64) (one sector32_0_65)) (join (one sector32_0_66) (one sector32_0_67))) (join (join (one sector32_0_68) (one sector32_0_69)) (join (one sector32_0_70) (one sector32_0_71)))) (join (join (join (one sector32_0_72) (one sector32_0_73)) (join (one sector32_0_74) (one sector32_0_75))) (join (join (one sector32_0_76) (one sector32_0_77)) (join (one sector32_0_78) (one sector32_0_79))))) (join (join (join (join (one sector32_0_80) (one sector32_0_81)) (join (one sector32_0_82) (one sector32_0_83))) (join (join (one sector32_0_84) (one sector32_0_85)) (join (one sector32_0_86) (one sector32_0_87)))) (join (join (join (one sector32_0_88) (one sector32_0_89)) (join (one sector32_0_90) (one sector32_0_91))) (join (join (one sector32_0_92) (one sector32_0_93)) (join (one sector32_0_94) (one sector32_0_95)))))) (join (join (join (join (join (one sector32_0_96) (one sector32_0_97)) (join (one sector32_0_98) (one sector32_0_99))) (join (join (one sector32_0_100) (one sector32_0_101)) (join (one sector32_0_102) (one sector32_0_103)))) (join (join (join (one sector32_0_104) (one sector32_0_105)) (join (one sector32_0_106) (one sector32_0_107))) (join (join (one sector32_0_108) (one sector32_0_109)) (join (one sector32_0_110) (one sector32_0_111))))) (join (join (join (join (one sector32_0_112) (one sector32_0_113)) (join (one sector32_0_114) (one sector32_0_115))) (join (join (one sector32_0_116) (one sector32_0_117)) (join (one sector32_0_118) (one sector32_0_119)))) (join (join (join (one sector32_0_120) (one sector32_0_121)) (join (one sector32_0_122) (one sector32_0_123))) (join (join (one sector32_0_124) (one sector32_0_125)) (join (one sector32_0_126) (one sector32_0_127)))))))

theorem den_matrix32_1 : Denominators matrix32_1 :=
  ofTiles (by decide +kernel) (by decide +kernel) (join (join (join (join (join (join (one sector32_1_64) (one sector32_1_65)) (join (one sector32_1_66) (one sector32_1_67))) (join (join (one sector32_1_68) (one sector32_1_69)) (join (one sector32_1_70) (one sector32_1_71)))) (join (join (join (one sector32_1_72) (one sector32_1_73)) (join (one sector32_1_74) (one sector32_1_75))) (join (join (one sector32_1_76) (one sector32_1_77)) (join (one sector32_1_78) (one sector32_1_79))))) (join (join (join (join (one sector32_1_80) (one sector32_1_81)) (join (one sector32_1_82) (one sector32_1_83))) (join (join (one sector32_1_84) (one sector32_1_85)) (join (one sector32_1_86) (one sector32_1_87)))) (join (join (join (one sector32_1_88) (one sector32_1_89)) (join (one sector32_1_90) (one sector32_1_91))) (join (join (one sector32_1_92) (one sector32_1_93)) (join (one sector32_1_94) (one sector32_1_95)))))) (join (join (join (join (join (one sector32_1_96) (one sector32_1_97)) (join (one sector32_1_98) (one sector32_1_99))) (join (join (one sector32_1_100) (one sector32_1_101)) (join (one sector32_1_102) (one sector32_1_103)))) (join (join (join (one sector32_1_104) (one sector32_1_105)) (join (one sector32_1_106) (one sector32_1_107))) (join (join (one sector32_1_108) (one sector32_1_109)) (join (one sector32_1_110) (one sector32_1_111))))) (join (join (join (join (one sector32_1_112) (one sector32_1_113)) (join (one sector32_1_114) (one sector32_1_115))) (join (join (one sector32_1_116) (one sector32_1_117)) (join (one sector32_1_118) (one sector32_1_119)))) (join (join (join (one sector32_1_120) (one sector32_1_121)) (join (one sector32_1_122) (one sector32_1_123))) (join (join (one sector32_1_124) (one sector32_1_125)) (join (one sector32_1_126) (one sector32_1_127)))))))

theorem cert32 : Certified fields32 := (cons den_matrix32_0 (cons den_matrix32_1 nil))

#print axioms SunProfile.cert32

end SunProfile
