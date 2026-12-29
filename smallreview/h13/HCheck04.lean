import HMarks04
import HMarks14

namespace SunThirteen
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096
set_option Elab.async false
theorem checked4 : check 4 marks4 marks14 = true := by decide +kernel
#print axioms checked4
end SunThirteen
