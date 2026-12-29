import SunMasks17
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line17_1552 : batch plan17 1552 4 = true := by decide +kernel
private theorem line17_1556 : batch plan17 1556 4 = true := by decide +kernel
private theorem line17_1560 : batch plan17 1560 4 = true := by decide +kernel
private theorem line17_1564 : batch plan17 1564 4 = true := by decide +kernel
private theorem line17_1568 : batch plan17 1568 4 = true := by decide +kernel
private theorem line17_1572 : batch plan17 1572 4 = true := by decide +kernel
private theorem line17_1576 : batch plan17 1576 4 = true := by decide +kernel

theorem check17_28 : RangeOK plan17 1552 1580 :=
  (stitch (stitch (ofBatch line17_1552) (stitch (ofBatch line17_1556) (ofBatch line17_1560))) (stitch (stitch (ofBatch line17_1564) (ofBatch line17_1568)) (stitch (ofBatch line17_1572) (ofBatch line17_1576))))

#print axioms SunPack.check17_28
end SunPack
