import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_1480 : batch plan19 1480 3 = true := by decide +kernel
private theorem line19_1483 : batch plan19 1483 3 = true := by decide +kernel
private theorem line19_1486 : batch plan19 1486 3 = true := by decide +kernel
private theorem line19_1489 : batch plan19 1489 3 = true := by decide +kernel
private theorem line19_1492 : batch plan19 1492 3 = true := by decide +kernel
private theorem line19_1495 : batch plan19 1495 3 = true := by decide +kernel
private theorem line19_1498 : batch plan19 1498 3 = true := by decide +kernel
private theorem line19_1501 : batch plan19 1501 3 = true := by decide +kernel
private theorem line19_1504 : batch plan19 1504 3 = true := by decide +kernel
private theorem line19_1507 : batch plan19 1507 3 = true := by decide +kernel
private theorem line19_1510 : batch plan19 1510 3 = true := by decide +kernel
private theorem line19_1513 : batch plan19 1513 3 = true := by decide +kernel

theorem check19_35 : RangeOK plan19 1480 1516 :=
  (stitch (stitch (stitch (ofBatch line19_1480) (stitch (ofBatch line19_1483) (ofBatch line19_1486))) (stitch (ofBatch line19_1489) (stitch (ofBatch line19_1492) (ofBatch line19_1495)))) (stitch (stitch (ofBatch line19_1498) (stitch (ofBatch line19_1501) (ofBatch line19_1504))) (stitch (ofBatch line19_1507) (stitch (ofBatch line19_1510) (ofBatch line19_1513)))))

#print axioms SunPack.check19_35
end SunPack
