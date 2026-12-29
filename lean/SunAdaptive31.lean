import SunBranch31_0_31

/-! # All adaptive anchor positions at length 31 -/
namespace SunAdjust
theorem adaptive31 (schedules : Jobs 31 family31) : SunExact.BlockAt 31 :=
  adjusted safe31 schedules checked31_0_31
end SunAdjust
#print axioms SunAdjust.adaptive31
