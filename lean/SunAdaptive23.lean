import SunBranch23_0_1
import SunBranch23_1_2
import SunBranch23_2_3
import SunBranch23_3_4
import SunBranch23_4_5
import SunBranch23_5_6
import SunBranch23_6_8
import SunBranch23_8_10
import SunBranch23_10_12
import SunBranch23_12_14
import SunBranch23_14_16
import SunBranch23_16_17
import SunBranch23_17_18
import SunBranch23_18_19
import SunBranch23_19_20
import SunBranch23_20_21
import SunBranch23_21_22
import SunBranch23_22_23

/-! # All adaptive anchor positions at length 23 -/
namespace SunAdjust
theorem adaptive23 (schedules : Jobs 23 family23) : SunExact.BlockAt 23 :=
  adjusted safe23 schedules (combine checked23_0_1 (combine checked23_1_2 (combine checked23_2_3 (combine checked23_3_4 (combine checked23_4_5 (combine checked23_5_6 (combine checked23_6_8 (combine checked23_8_10 (combine checked23_10_12 (combine checked23_12_14 (combine checked23_14_16 (combine checked23_16_17 (combine checked23_17_18 (combine checked23_18_19 (combine checked23_19_20 (combine checked23_20_21 (combine checked23_21_22 checked23_22_23)))))))))))))))))
end SunAdjust
#print axioms SunAdjust.adaptive23
