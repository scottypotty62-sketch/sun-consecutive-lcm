import HMarks06
import HMarks12

namespace SunThirteen
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096
set_option Elab.async false
theorem checked6 : check 6 marks6 marks12 = true := by decide +kernel
#print axioms checked6
end SunThirteen
