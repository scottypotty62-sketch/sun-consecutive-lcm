import HMarks08
import HMarks10

namespace SunThirteen
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096
set_option Elab.async false
theorem checked8 : check 8 marks8 marks10 = true := by decide +kernel
#print axioms checked8
end SunThirteen
