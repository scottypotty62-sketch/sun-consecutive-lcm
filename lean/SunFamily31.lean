import SunJump

/-! # Adaptive startup certificates at length 31
Every scale has a fixed allowance for the number of occupied sites.
The ordinary layout certificates in Jobs are checked separately.
-/
namespace SunAdjust
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

def family31 : Family := ⟨1208925819614629174706176,10,16286585271694955,68719476736,108,[(2, 4), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (29, 1)],[(1, 10), (2, 9), (4, 9), (7, 9)]⟩

theorem safe31 : Safe 31 family31 := by decide +kernel
end SunAdjust
#print axioms SunAdjust.safe31
