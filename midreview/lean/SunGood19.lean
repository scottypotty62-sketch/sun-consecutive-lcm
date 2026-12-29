import SunMasks19
import SunGood

/-! Exact kernel verification of the additional divisor mask. -/

namespace SunPack
set_option maxRecDepth 20000
set_option maxHeartbeats 30000000

theorem good19 : Good plan19 := ofMaskCheck (by decide +kernel)
#print axioms good19
end SunPack
