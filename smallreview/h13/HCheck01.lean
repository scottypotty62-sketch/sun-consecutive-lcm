import HMarks01
import HMarks17

namespace SunThirteen
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096
set_option Elab.async false
theorem checked1 : check 1 marks1 marks17 = true := by decide +kernel
#print axioms checked1
end SunThirteen
