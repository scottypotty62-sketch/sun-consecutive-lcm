import SunMasks20
import SunGood

/-! Exact kernel verification of the additional divisor mask. -/

namespace SunPack
set_option maxRecDepth 20000
set_option maxHeartbeats 30000000

theorem good20 : Good plan20 := ofMaskCheck (by decide +kernel)
#print axioms good20
end SunPack
