import SunMasks18
import SunGood

/-! Exact kernel verification of the additional divisor mask. -/

namespace SunPack
set_option maxRecDepth 20000
set_option maxHeartbeats 30000000

theorem good18 : Good plan18 := ofMaskCheck (by decide +kernel)
#print axioms good18
end SunPack
