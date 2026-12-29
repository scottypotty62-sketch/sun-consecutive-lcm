import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line23_1552 : batch plan23 1552 4 = true := by decide +kernel
private theorem line23_1556 : batch plan23 1556 4 = true := by decide +kernel
private theorem line23_1560 : batch plan23 1560 4 = true := by decide +kernel
private theorem line23_1564 : batch plan23 1564 4 = true := by decide +kernel
private theorem line23_1568 : batch plan23 1568 4 = true := by decide +kernel
private theorem line23_1572 : batch plan23 1572 4 = true := by decide +kernel
private theorem line23_1576 : batch plan23 1576 4 = true := by decide +kernel
private theorem line23_1580 : batch plan23 1580 4 = true := by decide +kernel
private theorem line23_1584 : batch plan23 1584 4 = true := by decide +kernel
private theorem line23_1588 : batch plan23 1588 4 = true := by decide +kernel
private theorem line23_1592 : batch plan23 1592 4 = true := by decide +kernel
private theorem line23_1596 : batch plan23 1596 4 = true := by decide +kernel

theorem check23_28 : RangeOK plan23 1552 1600 :=
  (stitch (stitch (stitch (ofBatch line23_1552) (stitch (ofBatch line23_1556) (ofBatch line23_1560))) (stitch (ofBatch line23_1564) (stitch (ofBatch line23_1568) (ofBatch line23_1572)))) (stitch (stitch (ofBatch line23_1576) (stitch (ofBatch line23_1580) (ofBatch line23_1584))) (stitch (ofBatch line23_1588) (stitch (ofBatch line23_1592) (ofBatch line23_1596)))))

#print axioms SunPack.check23_28
end SunPack
