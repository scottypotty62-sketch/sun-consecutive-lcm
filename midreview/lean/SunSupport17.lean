import SunFields
import SunFields17

/-! Shared divisor profile for the length 17 schedules. -/

namespace SunProfile
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

def p17 : Grid := ⟨24908083200,35,0,0,35,0x100000300000700000700000b00000f00001700001700001a00003500003600003e00003e00003e00003f00003f00004f00004f00003f00003f00003e00003e00003e00003600002b00001a00001700001700000f00000b000007000007000003000001000000⟩

theorem field17 : Field 17 p17 :=
  shared cert17 (by decide +kernel)

#print axioms field17
end SunProfile
