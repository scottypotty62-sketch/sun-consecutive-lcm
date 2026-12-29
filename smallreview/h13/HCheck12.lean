import HMarks12
import HMarks06

namespace SunThirteen
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096
set_option Elab.async false
theorem checked12 : check 12 marks12 marks6 = true := by decide +kernel
#print axioms checked12
end SunThirteen
