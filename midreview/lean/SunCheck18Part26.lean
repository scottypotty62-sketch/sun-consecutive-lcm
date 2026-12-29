import SunMasks18
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line18_1456 : batch plan18 1456 4 = true := by decide +kernel
private theorem line18_1460 : batch plan18 1460 4 = true := by decide +kernel
private theorem line18_1464 : batch plan18 1464 4 = true := by decide +kernel
private theorem line18_1468 : batch plan18 1468 4 = true := by decide +kernel
private theorem line18_1472 : batch plan18 1472 4 = true := by decide +kernel
private theorem line18_1476 : batch plan18 1476 4 = true := by decide +kernel
private theorem line18_1480 : batch plan18 1480 4 = true := by decide +kernel
private theorem line18_1484 : batch plan18 1484 4 = true := by decide +kernel
private theorem line18_1488 : batch plan18 1488 4 = true := by decide +kernel
private theorem line18_1492 : batch plan18 1492 4 = true := by decide +kernel
private theorem line18_1496 : batch plan18 1496 4 = true := by decide +kernel
private theorem line18_1500 : batch plan18 1500 4 = true := by decide +kernel

theorem check18_26 : RangeOK plan18 1456 1504 :=
  (stitch (stitch (stitch (ofBatch line18_1456) (stitch (ofBatch line18_1460) (ofBatch line18_1464))) (stitch (ofBatch line18_1468) (stitch (ofBatch line18_1472) (ofBatch line18_1476)))) (stitch (stitch (ofBatch line18_1480) (stitch (ofBatch line18_1484) (ofBatch line18_1488))) (stitch (ofBatch line18_1492) (stitch (ofBatch line18_1496) (ofBatch line18_1500)))))

#print axioms SunPack.check18_26
end SunPack
