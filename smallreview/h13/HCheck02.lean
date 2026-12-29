import HMarks02
import HMarks16

namespace SunThirteen
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096
set_option Elab.async false
theorem checked2 : check 2 marks2 marks16 = true := by decide +kernel
#print axioms checked2
end SunThirteen
