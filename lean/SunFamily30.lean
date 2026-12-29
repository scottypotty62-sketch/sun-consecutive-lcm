import SunJump

/-! # Adaptive startup certificates at length 30
Every scale has a fixed allowance for the number of occupied sites.
The ordinary layout certificates in Jobs are checked separately.
-/
namespace SunAdjust
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

def family30 : Family := ⟨604462909807314587353088,10,2973510046012910,34359738368,103,[(2, 4), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (29, 1)],[(1, 10), (2, 9), (7, 8)]⟩

theorem safe30 : Safe 30 family30 := by decide +kernel
end SunAdjust
#print axioms SunAdjust.safe30
