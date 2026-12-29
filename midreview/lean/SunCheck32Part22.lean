import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line32_1520 : batch plan32 1520 4 = true := by decide +kernel
private theorem line32_1524 : batch plan32 1524 4 = true := by decide +kernel
private theorem line32_1528 : batch plan32 1528 4 = true := by decide +kernel
private theorem line32_1532 : batch plan32 1532 4 = true := by decide +kernel
private theorem line32_1536 : batch plan32 1536 4 = true := by decide +kernel
private theorem line32_1540 : batch plan32 1540 4 = true := by decide +kernel
private theorem line32_1544 : batch plan32 1544 4 = true := by decide +kernel
private theorem line32_1548 : batch plan32 1548 4 = true := by decide +kernel
private theorem line32_1552 : batch plan32 1552 4 = true := by decide +kernel
private theorem line32_1556 : batch plan32 1556 4 = true := by decide +kernel
private theorem line32_1560 : batch plan32 1560 4 = true := by decide +kernel
private theorem line32_1564 : batch plan32 1564 4 = true := by decide +kernel

theorem check32_22 : RangeOK plan32 1520 1568 :=
  (stitch (stitch (stitch (ofBatch line32_1520) (stitch (ofBatch line32_1524) (ofBatch line32_1528))) (stitch (ofBatch line32_1532) (stitch (ofBatch line32_1536) (ofBatch line32_1540)))) (stitch (stitch (ofBatch line32_1544) (stitch (ofBatch line32_1548) (ofBatch line32_1552))) (stitch (ofBatch line32_1556) (stitch (ofBatch line32_1560) (ofBatch line32_1564)))))

#print axioms SunPack.check32_22
end SunPack
