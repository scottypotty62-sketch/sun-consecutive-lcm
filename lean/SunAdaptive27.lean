import SunBranch27_0_25
import SunBranch27_25_27

/-! # All adaptive anchor positions at length 27 -/
namespace SunAdjust
theorem adaptive27 (schedules : Jobs 27 family27) : SunExact.BlockAt 27 :=
  adjusted safe27 schedules (combine checked27_0_25 checked27_25_27)
end SunAdjust
#print axioms SunAdjust.adaptive27
