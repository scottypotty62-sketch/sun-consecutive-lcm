import HMarks03
import HMarks15

namespace SunThirteen
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096
set_option Elab.async false
theorem checked3 : check 3 marks3 marks15 = true := by decide +kernel
#print axioms checked3
end SunThirteen
