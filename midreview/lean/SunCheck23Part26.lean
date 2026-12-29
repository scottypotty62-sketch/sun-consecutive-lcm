import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line23_1456 : batch plan23 1456 4 = true := by decide +kernel
private theorem line23_1460 : batch plan23 1460 4 = true := by decide +kernel
private theorem line23_1464 : batch plan23 1464 4 = true := by decide +kernel
private theorem line23_1468 : batch plan23 1468 4 = true := by decide +kernel
private theorem line23_1472 : batch plan23 1472 4 = true := by decide +kernel
private theorem line23_1476 : batch plan23 1476 4 = true := by decide +kernel
private theorem line23_1480 : batch plan23 1480 4 = true := by decide +kernel
private theorem line23_1484 : batch plan23 1484 4 = true := by decide +kernel
private theorem line23_1488 : batch plan23 1488 4 = true := by decide +kernel
private theorem line23_1492 : batch plan23 1492 4 = true := by decide +kernel
private theorem line23_1496 : batch plan23 1496 4 = true := by decide +kernel
private theorem line23_1500 : batch plan23 1500 4 = true := by decide +kernel

theorem check23_26 : RangeOK plan23 1456 1504 :=
  (stitch (stitch (stitch (ofBatch line23_1456) (stitch (ofBatch line23_1460) (ofBatch line23_1464))) (stitch (ofBatch line23_1468) (stitch (ofBatch line23_1472) (ofBatch line23_1476)))) (stitch (stitch (ofBatch line23_1480) (stitch (ofBatch line23_1484) (ofBatch line23_1488))) (stitch (ofBatch line23_1492) (stitch (ofBatch line23_1496) (ofBatch line23_1500)))))

#print axioms SunPack.check23_26
end SunPack
