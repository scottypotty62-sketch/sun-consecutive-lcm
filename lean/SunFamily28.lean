import SunJump

/-! # Adaptive startup certificates at length 28
Every scale has a fixed allowance for the number of occupied sites.
The ordinary layout certificates in Jobs are checked separately.
-/
namespace SunAdjust
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

def family28 : Family := ⟨73786976294838206464,9,104349745809073,4294967296,94,[(2, 4), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1)],[(1, 9), (2, 8), (4, 8), (7, 8), (21, 8)]⟩

theorem safe28 : Safe 28 family28 := by decide +kernel
end SunAdjust
#print axioms SunAdjust.safe28
