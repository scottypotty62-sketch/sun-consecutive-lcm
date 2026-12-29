import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line32_2912 : batch plan32 2912 4 = true := by decide +kernel

theorem check32_51 : RangeOK plan32 2912 2916 :=
  (ofBatch line32_2912)

#print axioms SunPack.check32_51
end SunPack
