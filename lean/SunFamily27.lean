import SunJump

/-! # Adaptive startup certificates at length 27
Every scale has a fixed allowance for the number of occupied sites.
The ordinary layout certificates in Jobs are checked separately.
-/
namespace SunAdjust
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

def family27 : Family := ⟨1630477228166597888,9,20082117944245,1073741824,89,[(2, 4), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1)],[(1, 9), (2, 9), (3, 8), (4, 8), (77, 7)]⟩

theorem safe27 : Safe 27 family27 := by decide +kernel
end SunAdjust
#print axioms SunAdjust.safe27
