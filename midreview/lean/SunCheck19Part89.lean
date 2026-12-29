import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_3424 : batch plan19 3424 3 = true := by decide +kernel
private theorem line19_3427 : batch plan19 3427 3 = true := by decide +kernel

theorem check19_89 : RangeOK plan19 3424 3430 :=
  (stitch (ofBatch line19_3424) (ofBatch line19_3427))

#print axioms SunPack.check19_89
end SunPack
