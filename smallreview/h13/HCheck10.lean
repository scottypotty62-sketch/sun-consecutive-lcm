import HMarks10
import HMarks08

namespace SunThirteen
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096
set_option Elab.async false
theorem checked10 : check 10 marks10 marks8 = true := by decide +kernel
#print axioms checked10
end SunThirteen
