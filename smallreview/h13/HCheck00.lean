import HMarks00

namespace SunThirteen
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096
set_option Elab.async false
theorem checked0 : check 0 marks0 marks0 = true := by decide +kernel
#print axioms checked0
end SunThirteen
