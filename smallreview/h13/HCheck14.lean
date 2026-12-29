import HMarks14
import HMarks04

namespace SunThirteen
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096
set_option Elab.async false
theorem checked14 : check 14 marks14 marks4 = true := by decide +kernel
#print axioms checked14
end SunThirteen
