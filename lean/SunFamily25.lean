import SunJump

/-! # Adaptive startup certificates at length 25
Every scale has a fixed allowance for the number of occupied sites.
The ordinary layout certificates in Jobs are checked separately.
-/
namespace SunAdjust
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

def family25 : Family := ⟨1125899906842624,9,787685471322,134217728,80,[(2, 4), (3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1)],[(1, 9), (2, 9), (3, 8), (4, 8), (5, 8), (7, 8), (9, 8), (10, 8), (22, 8), (88, 7), (1210, 5)]⟩

theorem safe25 : Safe 25 family25 := by decide +kernel
end SunAdjust
#print axioms SunAdjust.safe25
