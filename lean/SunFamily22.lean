import SunJump22

/-! # Adaptive startup certificates at length 22
Every scale has a fixed allowance for the number of occupied sites.
The ordinary layout certificates in Jobs are checked separately.
-/
namespace SunAdjust22
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

def family22 : Family := ⟨274877906944,8,7147792818,4194304,66,[(2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1)],[(1, 8), (2, 8), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8), (8, 8), (9, 8), (11, 8), (13, 7), (14, 7), (15, 7), (16, 7), (32, 6), (33, 6), (77, 6), (88, 6), (128, 6), (132, 6), (484, 6), (3872, 4)]⟩

theorem safe22 : Safe 22 family22 := by decide +kernel
end SunAdjust22
#print axioms SunAdjust22.safe22
