import SunBranch22_0_1
import SunBranch22_1_2
import SunBranch22_2_3
import SunBranch22_3_4
import SunBranch22_4_5
import SunBranch22_5_6
import SunBranch22_6_8
import SunBranch22_8_10
import SunBranch22_10_11
import SunBranch22_11_13
import SunBranch22_13_15
import SunBranch22_15_16
import SunBranch22_16_17
import SunBranch22_17_18
import SunBranch22_18_19
import SunBranch22_19_20
import SunBranch22_20_21
import SunBranch22_21_22

/-! # All adaptive anchor positions at length 22 -/
namespace SunAdjust22
theorem adaptive22 (schedules : Jobs 22 family22) : SunExact.BlockAt 22 :=
  adjusted safe22 schedules (combine checked22_0_1 (combine checked22_1_2 (combine checked22_2_3 (combine checked22_3_4 (combine checked22_4_5 (combine checked22_5_6 (combine checked22_6_8 (combine checked22_8_10 (combine checked22_10_11 (combine checked22_11_13 (combine checked22_13_15 (combine checked22_15_16 (combine checked22_16_17 (combine checked22_17_18 (combine checked22_18_19 (combine checked22_19_20 (combine checked22_20_21 checked22_21_22)))))))))))))))))
end SunAdjust22
#print axioms SunAdjust22.adaptive22
