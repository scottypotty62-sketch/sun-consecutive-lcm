import SunThin20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_1440 : batch thin20 1440 4 = true := by decide +kernel
private theorem line20_1444 : batch thin20 1444 4 = true := by decide +kernel
private theorem line20_1448 : batch thin20 1448 4 = true := by decide +kernel
private theorem line20_1452 : batch thin20 1452 4 = true := by decide +kernel
private theorem line20_1456 : batch thin20 1456 4 = true := by decide +kernel
private theorem line20_1460 : batch thin20 1460 4 = true := by decide +kernel
private theorem line20_1464 : batch thin20 1464 4 = true := by decide +kernel
private theorem line20_1468 : batch thin20 1468 4 = true := by decide +kernel
private theorem line20_1472 : batch thin20 1472 4 = true := by decide +kernel
private theorem line20_1476 : batch thin20 1476 4 = true := by decide +kernel

theorem check20_31 : RangeOK thin20 1440 1480 :=
  (stitch (stitch (stitch (ofBatch line20_1440) (ofBatch line20_1444)) (stitch (ofBatch line20_1448) (stitch (ofBatch line20_1452) (ofBatch line20_1456)))) (stitch (stitch (ofBatch line20_1460) (ofBatch line20_1464)) (stitch (ofBatch line20_1468) (stitch (ofBatch line20_1472) (ofBatch line20_1476)))))

#print axioms SunPack.check20_31
end SunPack
