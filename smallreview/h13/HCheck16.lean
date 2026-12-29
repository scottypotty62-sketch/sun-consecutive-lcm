import HMarks16
import HMarks02

namespace SunThirteen
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096
set_option Elab.async false
theorem checked16 : check 16 marks16 marks2 = true := by decide +kernel
#print axioms checked16
end SunThirteen
