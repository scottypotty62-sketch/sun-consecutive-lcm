import SunJump

/-! # Adaptive startup certificates at length 23
Every scale has a fixed allowance for the number of occupied sites.
The ordinary layout certificates in Jobs are checked separately.
-/
namespace SunAdjust
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

def family23 : Family := ⟨1099511627776,8,33526120082,16777216,70,[(2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1)],[(1, 8), (2, 8), (3, 8), (4, 8), (5, 7), (6, 7), (7, 7), (11, 7), (32, 6), (77, 6), (88, 7), (3872, 5)]⟩

theorem safe23 : Safe 23 family23 := by decide +kernel
end SunAdjust
#print axioms SunAdjust.safe23
