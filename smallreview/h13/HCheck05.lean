import HMarks05
import HMarks13

namespace SunThirteen
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096
set_option Elab.async false
theorem checked5 : check 5 marks5 marks13 = true := by decide +kernel
#print axioms checked5
end SunThirteen
