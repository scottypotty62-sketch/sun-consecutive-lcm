import SunThin20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_1560 : batch thin20 1560 4 = true := by decide +kernel
private theorem line20_1564 : batch thin20 1564 4 = true := by decide +kernel
private theorem line20_1568 : batch thin20 1568 4 = true := by decide +kernel
private theorem line20_1572 : batch thin20 1572 4 = true := by decide +kernel
private theorem line20_1576 : batch thin20 1576 4 = true := by decide +kernel
private theorem line20_1580 : batch thin20 1580 4 = true := by decide +kernel
private theorem line20_1584 : batch thin20 1584 4 = true := by decide +kernel
private theorem line20_1588 : batch thin20 1588 4 = true := by decide +kernel
private theorem line20_1592 : batch thin20 1592 4 = true := by decide +kernel
private theorem line20_1596 : batch thin20 1596 4 = true := by decide +kernel

theorem check20_34 : RangeOK thin20 1560 1600 :=
  (stitch (stitch (stitch (ofBatch line20_1560) (ofBatch line20_1564)) (stitch (ofBatch line20_1568) (stitch (ofBatch line20_1572) (ofBatch line20_1576)))) (stitch (stitch (ofBatch line20_1580) (ofBatch line20_1584)) (stitch (ofBatch line20_1588) (stitch (ofBatch line20_1592) (ofBatch line20_1596)))))

#print axioms SunPack.check20_34
end SunPack
