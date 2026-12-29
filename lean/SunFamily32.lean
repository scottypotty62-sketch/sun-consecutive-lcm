import SunJump

/-! # Adaptive startup certificates at length 32
Every scale has a fixed allowance for the number of occupied sites.
The ordinary layout certificates in Jobs are checked separately.
-/
namespace SunAdjust
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

def family32 : Family := ⟨154742504910672534362390528,11,90679869067935485,274877906944,113,[(2, 5), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (29, 1), (31, 1)],[(1, 11), (2, 10), (3, 10)]⟩

theorem safe32 : Safe 32 family32 := by decide +kernel
end SunAdjust
#print axioms SunAdjust.safe32
