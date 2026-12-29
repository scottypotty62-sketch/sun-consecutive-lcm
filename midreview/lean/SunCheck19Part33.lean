import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_1408 : batch plan19 1408 3 = true := by decide +kernel
private theorem line19_1411 : batch plan19 1411 3 = true := by decide +kernel
private theorem line19_1414 : batch plan19 1414 3 = true := by decide +kernel
private theorem line19_1417 : batch plan19 1417 3 = true := by decide +kernel
private theorem line19_1420 : batch plan19 1420 3 = true := by decide +kernel
private theorem line19_1423 : batch plan19 1423 3 = true := by decide +kernel
private theorem line19_1426 : batch plan19 1426 3 = true := by decide +kernel
private theorem line19_1429 : batch plan19 1429 3 = true := by decide +kernel
private theorem line19_1432 : batch plan19 1432 3 = true := by decide +kernel
private theorem line19_1435 : batch plan19 1435 3 = true := by decide +kernel
private theorem line19_1438 : batch plan19 1438 3 = true := by decide +kernel
private theorem line19_1441 : batch plan19 1441 3 = true := by decide +kernel

theorem check19_33 : RangeOK plan19 1408 1444 :=
  (stitch (stitch (stitch (ofBatch line19_1408) (stitch (ofBatch line19_1411) (ofBatch line19_1414))) (stitch (ofBatch line19_1417) (stitch (ofBatch line19_1420) (ofBatch line19_1423)))) (stitch (stitch (ofBatch line19_1426) (stitch (ofBatch line19_1429) (ofBatch line19_1432))) (stitch (ofBatch line19_1435) (stitch (ofBatch line19_1438) (ofBatch line19_1441)))))

#print axioms SunPack.check19_33
end SunPack
