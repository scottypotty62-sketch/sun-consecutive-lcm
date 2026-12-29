import SunBranch26_0_22
import SunBranch26_22_26

/-! # All adaptive anchor positions at length 26 -/
namespace SunAdjust
theorem adaptive26 (schedules : Jobs 26 family26) : SunExact.BlockAt 26 :=
  adjusted safe26 schedules (combine checked26_0_22 checked26_22_26)
end SunAdjust
#print axioms SunAdjust.adaptive26
