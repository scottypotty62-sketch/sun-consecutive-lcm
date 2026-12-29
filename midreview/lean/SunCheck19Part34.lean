import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_1444 : batch plan19 1444 3 = true := by decide +kernel
private theorem line19_1447 : batch plan19 1447 3 = true := by decide +kernel
private theorem line19_1450 : batch plan19 1450 3 = true := by decide +kernel
private theorem line19_1453 : batch plan19 1453 3 = true := by decide +kernel
private theorem line19_1456 : batch plan19 1456 3 = true := by decide +kernel
private theorem line19_1459 : batch plan19 1459 3 = true := by decide +kernel
private theorem line19_1462 : batch plan19 1462 3 = true := by decide +kernel
private theorem line19_1465 : batch plan19 1465 3 = true := by decide +kernel
private theorem line19_1468 : batch plan19 1468 3 = true := by decide +kernel
private theorem line19_1471 : batch plan19 1471 3 = true := by decide +kernel
private theorem line19_1474 : batch plan19 1474 3 = true := by decide +kernel
private theorem line19_1477 : batch plan19 1477 3 = true := by decide +kernel

theorem check19_34 : RangeOK plan19 1444 1480 :=
  (stitch (stitch (stitch (ofBatch line19_1444) (stitch (ofBatch line19_1447) (ofBatch line19_1450))) (stitch (ofBatch line19_1453) (stitch (ofBatch line19_1456) (ofBatch line19_1459)))) (stitch (stitch (ofBatch line19_1462) (stitch (ofBatch line19_1465) (ofBatch line19_1468))) (stitch (ofBatch line19_1471) (stitch (ofBatch line19_1474) (ofBatch line19_1477)))))

#print axioms SunPack.check19_34
end SunPack
