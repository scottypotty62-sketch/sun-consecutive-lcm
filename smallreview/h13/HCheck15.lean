import HMarks15
import HMarks03

namespace SunThirteen
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096
set_option Elab.async false
theorem checked15 : check 15 marks15 marks3 = true := by decide +kernel
#print axioms checked15
end SunThirteen
