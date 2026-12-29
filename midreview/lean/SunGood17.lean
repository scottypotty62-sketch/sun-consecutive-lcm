import SunMasks17
import SunGood

/-! Exact kernel verification of the additional divisor mask. -/

namespace SunPack
set_option maxRecDepth 20000
set_option maxHeartbeats 30000000

theorem good17 : Good plan17 := ofMaskCheck (by decide +kernel)
#print axioms good17
end SunPack
