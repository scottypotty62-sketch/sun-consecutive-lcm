import HMarks11
import HMarks07

namespace SunThirteen
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096
set_option Elab.async false
theorem checked11 : check 11 marks11 marks7 = true := by decide +kernel
#print axioms checked11
end SunThirteen
