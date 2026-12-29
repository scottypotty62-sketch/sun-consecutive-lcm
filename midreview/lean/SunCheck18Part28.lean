import SunMasks18
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line18_1552 : batch plan18 1552 4 = true := by decide +kernel
private theorem line18_1556 : batch plan18 1556 4 = true := by decide +kernel
private theorem line18_1560 : batch plan18 1560 4 = true := by decide +kernel
private theorem line18_1564 : batch plan18 1564 4 = true := by decide +kernel
private theorem line18_1568 : batch plan18 1568 4 = true := by decide +kernel
private theorem line18_1572 : batch plan18 1572 4 = true := by decide +kernel
private theorem line18_1576 : batch plan18 1576 4 = true := by decide +kernel
private theorem line18_1580 : batch plan18 1580 4 = true := by decide +kernel
private theorem line18_1584 : batch plan18 1584 4 = true := by decide +kernel
private theorem line18_1588 : batch plan18 1588 4 = true := by decide +kernel
private theorem line18_1592 : batch plan18 1592 4 = true := by decide +kernel
private theorem line18_1596 : batch plan18 1596 4 = true := by decide +kernel

theorem check18_28 : RangeOK plan18 1552 1600 :=
  (stitch (stitch (stitch (ofBatch line18_1552) (stitch (ofBatch line18_1556) (ofBatch line18_1560))) (stitch (ofBatch line18_1564) (stitch (ofBatch line18_1568) (ofBatch line18_1572)))) (stitch (stitch (ofBatch line18_1576) (stitch (ofBatch line18_1580) (ofBatch line18_1584))) (stitch (ofBatch line18_1588) (stitch (ofBatch line18_1592) (ofBatch line18_1596)))))

#print axioms SunPack.check18_28
end SunPack
