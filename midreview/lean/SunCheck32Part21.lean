import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line32_1472 : batch plan32 1472 4 = true := by decide +kernel
private theorem line32_1476 : batch plan32 1476 4 = true := by decide +kernel
private theorem line32_1480 : batch plan32 1480 4 = true := by decide +kernel
private theorem line32_1484 : batch plan32 1484 4 = true := by decide +kernel
private theorem line32_1488 : batch plan32 1488 4 = true := by decide +kernel
private theorem line32_1492 : batch plan32 1492 4 = true := by decide +kernel
private theorem line32_1496 : batch plan32 1496 4 = true := by decide +kernel
private theorem line32_1500 : batch plan32 1500 4 = true := by decide +kernel
private theorem line32_1504 : batch plan32 1504 4 = true := by decide +kernel
private theorem line32_1508 : batch plan32 1508 4 = true := by decide +kernel
private theorem line32_1512 : batch plan32 1512 4 = true := by decide +kernel
private theorem line32_1516 : batch plan32 1516 4 = true := by decide +kernel

theorem check32_21 : RangeOK plan32 1472 1520 :=
  (stitch (stitch (stitch (ofBatch line32_1472) (stitch (ofBatch line32_1476) (ofBatch line32_1480))) (stitch (ofBatch line32_1484) (stitch (ofBatch line32_1488) (ofBatch line32_1492)))) (stitch (stitch (ofBatch line32_1496) (stitch (ofBatch line32_1500) (ofBatch line32_1504))) (stitch (ofBatch line32_1508) (stitch (ofBatch line32_1512) (ofBatch line32_1516)))))

#print axioms SunPack.check32_21
end SunPack
