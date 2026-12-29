import SunBranch30_0_30

/-! # All adaptive anchor positions at length 30 -/
namespace SunAdjust
theorem adaptive30 (schedules : Jobs 30 family30) : SunExact.BlockAt 30 :=
  adjusted safe30 schedules checked30_0_30
end SunAdjust
#print axioms SunAdjust.adaptive30
