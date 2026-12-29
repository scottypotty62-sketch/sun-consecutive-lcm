import HMarks13
import HMarks05

namespace SunThirteen
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096
set_option Elab.async false
theorem checked13 : check 13 marks13 marks5 = true := by decide +kernel
#print axioms checked13
end SunThirteen
