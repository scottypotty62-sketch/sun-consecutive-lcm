import SunJump

/-! # Adaptive startup certificates at length 24
Every scale has a fixed allowance for the number of occupied sites.
The ordinary layout certificates in Jobs are checked separately.
-/
namespace SunAdjust
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

def family24 : Family := ⟨17592186044416,9,160785623545,33554432,75,[(2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1)],[(1, 9), (2, 9), (3, 8), (4, 8), (5, 8), (7, 8), (9, 8), (11, 8), (15, 8), (22, 8), (24, 8), (63, 7), (65, 8), (784, 7), (3025, 6)]⟩

theorem safe24 : Safe 24 family24 := by decide +kernel
end SunAdjust
#print axioms SunAdjust.safe24
