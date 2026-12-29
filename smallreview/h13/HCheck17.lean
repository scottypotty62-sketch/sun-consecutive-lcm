import HMarks17
import HMarks01

namespace SunThirteen
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096
set_option Elab.async false
theorem checked17 : check 17 marks17 marks1 = true := by decide +kernel
#print axioms checked17
end SunThirteen
