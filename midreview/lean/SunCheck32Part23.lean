import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line32_1568 : batch plan32 1568 4 = true := by decide +kernel
private theorem line32_1572 : batch plan32 1572 4 = true := by decide +kernel
private theorem line32_1576 : batch plan32 1576 4 = true := by decide +kernel
private theorem line32_1580 : batch plan32 1580 4 = true := by decide +kernel
private theorem line32_1584 : batch plan32 1584 4 = true := by decide +kernel
private theorem line32_1588 : batch plan32 1588 4 = true := by decide +kernel
private theorem line32_1592 : batch plan32 1592 4 = true := by decide +kernel
private theorem line32_1596 : batch plan32 1596 4 = true := by decide +kernel
private theorem line32_1600 : batch plan32 1600 4 = true := by decide +kernel
private theorem line32_1604 : batch plan32 1604 4 = true := by decide +kernel
private theorem line32_1608 : batch plan32 1608 4 = true := by decide +kernel
private theorem line32_1612 : batch plan32 1612 4 = true := by decide +kernel

theorem check32_23 : RangeOK plan32 1568 1616 :=
  (stitch (stitch (stitch (ofBatch line32_1568) (stitch (ofBatch line32_1572) (ofBatch line32_1576))) (stitch (ofBatch line32_1580) (stitch (ofBatch line32_1584) (ofBatch line32_1588)))) (stitch (stitch (ofBatch line32_1592) (stitch (ofBatch line32_1596) (ofBatch line32_1600))) (stitch (ofBatch line32_1604) (stitch (ofBatch line32_1608) (ofBatch line32_1612)))))

#print axioms SunPack.check32_23
end SunPack
