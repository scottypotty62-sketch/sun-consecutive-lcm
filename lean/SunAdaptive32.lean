import SunBranch32_0_32

/-! # All adaptive anchor positions at length 32 -/
namespace SunAdjust
theorem adaptive32 (schedules : Jobs 32 family32) : SunExact.BlockAt 32 :=
  adjusted safe32 schedules checked32_0_32
end SunAdjust
#print axioms SunAdjust.adaptive32
