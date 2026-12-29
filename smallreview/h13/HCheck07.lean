import HMarks07
import HMarks11

namespace SunThirteen
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096
set_option Elab.async false
theorem checked7 : check 7 marks7 marks11 = true := by decide +kernel
#print axioms checked7
end SunThirteen
