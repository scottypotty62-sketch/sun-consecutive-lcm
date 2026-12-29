import SunThin20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_4120 : batch thin20 4120 2 = true := by decide +kernel

theorem check20_98 : RangeOK thin20 4120 4122 :=
  (ofBatch line20_4120)

#print axioms SunPack.check20_98
end SunPack
