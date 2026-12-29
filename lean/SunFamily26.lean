import SunJump

/-! # Adaptive startup certificates at length 26
Every scale has a fixed allowance for the number of occupied sites.
The ordinary layout certificates in Jobs are checked separately.
-/
namespace SunAdjust
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

def family26 : Family := ⟨72057594037927936,9,3938427356614,268435456,84,[(2, 4), (3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1)],[(1, 9), (2, 9), (3, 8), (7, 8), (9, 8), (77, 8)]⟩

theorem safe26 : Safe 26 family26 := by decide +kernel
end SunAdjust
#print axioms SunAdjust.safe26
