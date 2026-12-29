import SunBranch24_0_3
import SunBranch24_3_7
import SunBranch24_7_12
import SunBranch24_12_17
import SunBranch24_17_21
import SunBranch24_21_24

/-! # All adaptive anchor positions at length 24 -/
namespace SunAdjust
theorem adaptive24 (schedules : Jobs 24 family24) : SunExact.BlockAt 24 :=
  adjusted safe24 schedules (combine checked24_0_3 (combine checked24_3_7 (combine checked24_7_12 (combine checked24_12_17 (combine checked24_17_21 checked24_21_24)))))
end SunAdjust
#print axioms SunAdjust.adaptive24
