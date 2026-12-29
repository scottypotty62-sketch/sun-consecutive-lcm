import SunBranch28_0_28

/-! # All adaptive anchor positions at length 28 -/
namespace SunAdjust
theorem adaptive28 (schedules : Jobs 28 family28) : SunExact.BlockAt 28 :=
  adjusted safe28 schedules checked28_0_28
end SunAdjust
#print axioms SunAdjust.adaptive28
