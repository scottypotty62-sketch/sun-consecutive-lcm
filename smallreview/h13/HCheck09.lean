import HMarks09

namespace SunThirteen
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096
set_option Elab.async false
theorem checked9 : check 9 marks9 marks9 = true := by decide +kernel
#print axioms checked9
end SunThirteen
