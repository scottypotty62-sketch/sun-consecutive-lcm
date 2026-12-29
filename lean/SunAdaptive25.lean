import SunBranch25_0_6
import SunBranch25_6_14
import SunBranch25_14_21
import SunBranch25_21_25

/-! # All adaptive anchor positions at length 25 -/
namespace SunAdjust
theorem adaptive25 (schedules : Jobs 25 family25) : SunExact.BlockAt 25 :=
  adjusted safe25 schedules (combine checked25_0_6 (combine checked25_6_14 (combine checked25_14_21 checked25_21_25)))
end SunAdjust
#print axioms SunAdjust.adaptive25
