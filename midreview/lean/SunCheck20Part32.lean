import SunThin20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_1480 : batch thin20 1480 4 = true := by decide +kernel
private theorem line20_1484 : batch thin20 1484 4 = true := by decide +kernel
private theorem line20_1488 : batch thin20 1488 4 = true := by decide +kernel
private theorem line20_1492 : batch thin20 1492 4 = true := by decide +kernel
private theorem line20_1496 : batch thin20 1496 4 = true := by decide +kernel
private theorem line20_1500 : batch thin20 1500 4 = true := by decide +kernel
private theorem line20_1504 : batch thin20 1504 4 = true := by decide +kernel
private theorem line20_1508 : batch thin20 1508 4 = true := by decide +kernel
private theorem line20_1512 : batch thin20 1512 4 = true := by decide +kernel
private theorem line20_1516 : batch thin20 1516 4 = true := by decide +kernel

theorem check20_32 : RangeOK thin20 1480 1520 :=
  (stitch (stitch (stitch (ofBatch line20_1480) (ofBatch line20_1484)) (stitch (ofBatch line20_1488) (stitch (ofBatch line20_1492) (ofBatch line20_1496)))) (stitch (stitch (ofBatch line20_1500) (ofBatch line20_1504)) (stitch (ofBatch line20_1508) (stitch (ofBatch line20_1512) (ofBatch line20_1516)))))

#print axioms SunPack.check20_32
end SunPack
