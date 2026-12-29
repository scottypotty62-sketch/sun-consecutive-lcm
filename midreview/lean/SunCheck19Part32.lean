import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_1372 : batch plan19 1372 3 = true := by decide +kernel
private theorem line19_1375 : batch plan19 1375 3 = true := by decide +kernel
private theorem line19_1378 : batch plan19 1378 3 = true := by decide +kernel
private theorem line19_1381 : batch plan19 1381 3 = true := by decide +kernel
private theorem line19_1384 : batch plan19 1384 3 = true := by decide +kernel
private theorem line19_1387 : batch plan19 1387 3 = true := by decide +kernel
private theorem line19_1390 : batch plan19 1390 3 = true := by decide +kernel
private theorem line19_1393 : batch plan19 1393 3 = true := by decide +kernel
private theorem line19_1396 : batch plan19 1396 3 = true := by decide +kernel
private theorem line19_1399 : batch plan19 1399 3 = true := by decide +kernel
private theorem line19_1402 : batch plan19 1402 3 = true := by decide +kernel
private theorem line19_1405 : batch plan19 1405 3 = true := by decide +kernel

theorem check19_32 : RangeOK plan19 1372 1408 :=
  (stitch (stitch (stitch (ofBatch line19_1372) (stitch (ofBatch line19_1375) (ofBatch line19_1378))) (stitch (ofBatch line19_1381) (stitch (ofBatch line19_1384) (ofBatch line19_1387)))) (stitch (stitch (ofBatch line19_1390) (stitch (ofBatch line19_1393) (ofBatch line19_1396))) (stitch (ofBatch line19_1399) (stitch (ofBatch line19_1402) (ofBatch line19_1405)))))

#print axioms SunPack.check19_32
end SunPack
