import SunMasks17weak
import SunGood

/-! Exact kernel verification of the additional divisor mask. -/

namespace SunPack
set_option maxRecDepth 20000
set_option maxHeartbeats 30000000

theorem good17weak : Good plan17weak := ofMaskCheck (by decide +kernel)
#print axioms good17weak
end SunPack
