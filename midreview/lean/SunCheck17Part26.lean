import SunMasks17
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line17_1456 : batch plan17 1456 4 = true := by decide +kernel
private theorem line17_1460 : batch plan17 1460 4 = true := by decide +kernel
private theorem line17_1464 : batch plan17 1464 4 = true := by decide +kernel
private theorem line17_1468 : batch plan17 1468 4 = true := by decide +kernel
private theorem line17_1472 : batch plan17 1472 4 = true := by decide +kernel
private theorem line17_1476 : batch plan17 1476 4 = true := by decide +kernel
private theorem line17_1480 : batch plan17 1480 4 = true := by decide +kernel
private theorem line17_1484 : batch plan17 1484 4 = true := by decide +kernel
private theorem line17_1488 : batch plan17 1488 4 = true := by decide +kernel
private theorem line17_1492 : batch plan17 1492 4 = true := by decide +kernel
private theorem line17_1496 : batch plan17 1496 4 = true := by decide +kernel
private theorem line17_1500 : batch plan17 1500 4 = true := by decide +kernel

theorem check17_26 : RangeOK plan17 1456 1504 :=
  (stitch (stitch (stitch (ofBatch line17_1456) (stitch (ofBatch line17_1460) (ofBatch line17_1464))) (stitch (ofBatch line17_1468) (stitch (ofBatch line17_1472) (ofBatch line17_1476)))) (stitch (stitch (ofBatch line17_1480) (stitch (ofBatch line17_1484) (ofBatch line17_1488))) (stitch (ofBatch line17_1492) (stitch (ofBatch line17_1496) (ofBatch line17_1500)))))

#print axioms SunPack.check17_26
end SunPack
