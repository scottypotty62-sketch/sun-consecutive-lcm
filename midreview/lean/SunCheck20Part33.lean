import SunThin20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_1520 : batch thin20 1520 4 = true := by decide +kernel
private theorem line20_1524 : batch thin20 1524 4 = true := by decide +kernel
private theorem line20_1528 : batch thin20 1528 4 = true := by decide +kernel
private theorem line20_1532 : batch thin20 1532 4 = true := by decide +kernel
private theorem line20_1536 : batch thin20 1536 4 = true := by decide +kernel
private theorem line20_1540 : batch thin20 1540 4 = true := by decide +kernel
private theorem line20_1544 : batch thin20 1544 4 = true := by decide +kernel
private theorem line20_1548 : batch thin20 1548 4 = true := by decide +kernel
private theorem line20_1552 : batch thin20 1552 4 = true := by decide +kernel
private theorem line20_1556 : batch thin20 1556 4 = true := by decide +kernel

theorem check20_33 : RangeOK thin20 1520 1560 :=
  (stitch (stitch (stitch (ofBatch line20_1520) (ofBatch line20_1524)) (stitch (ofBatch line20_1528) (stitch (ofBatch line20_1532) (ofBatch line20_1536)))) (stitch (stitch (ofBatch line20_1540) (ofBatch line20_1544)) (stitch (ofBatch line20_1548) (stitch (ofBatch line20_1552) (ofBatch line20_1556)))))

#print axioms SunPack.check20_33
end SunPack
