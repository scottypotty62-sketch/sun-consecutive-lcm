import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_1516 : batch plan19 1516 3 = true := by decide +kernel
private theorem line19_1519 : batch plan19 1519 3 = true := by decide +kernel
private theorem line19_1522 : batch plan19 1522 3 = true := by decide +kernel
private theorem line19_1525 : batch plan19 1525 3 = true := by decide +kernel
private theorem line19_1528 : batch plan19 1528 3 = true := by decide +kernel
private theorem line19_1531 : batch plan19 1531 3 = true := by decide +kernel
private theorem line19_1534 : batch plan19 1534 3 = true := by decide +kernel
private theorem line19_1537 : batch plan19 1537 3 = true := by decide +kernel
private theorem line19_1540 : batch plan19 1540 3 = true := by decide +kernel
private theorem line19_1543 : batch plan19 1543 3 = true := by decide +kernel
private theorem line19_1546 : batch plan19 1546 3 = true := by decide +kernel
private theorem line19_1549 : batch plan19 1549 3 = true := by decide +kernel

theorem check19_36 : RangeOK plan19 1516 1552 :=
  (stitch (stitch (stitch (ofBatch line19_1516) (stitch (ofBatch line19_1519) (ofBatch line19_1522))) (stitch (ofBatch line19_1525) (stitch (ofBatch line19_1528) (ofBatch line19_1531)))) (stitch (stitch (ofBatch line19_1534) (stitch (ofBatch line19_1537) (ofBatch line19_1540))) (stitch (ofBatch line19_1543) (stitch (ofBatch line19_1546) (ofBatch line19_1549)))))

#print axioms SunPack.check19_36
end SunPack
