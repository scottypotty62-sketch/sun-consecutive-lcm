import SunMasks18
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line18_1408 : batch plan18 1408 4 = true := by decide +kernel
private theorem line18_1412 : batch plan18 1412 4 = true := by decide +kernel
private theorem line18_1416 : batch plan18 1416 4 = true := by decide +kernel
private theorem line18_1420 : batch plan18 1420 4 = true := by decide +kernel
private theorem line18_1424 : batch plan18 1424 4 = true := by decide +kernel
private theorem line18_1428 : batch plan18 1428 4 = true := by decide +kernel
private theorem line18_1432 : batch plan18 1432 4 = true := by decide +kernel
private theorem line18_1436 : batch plan18 1436 4 = true := by decide +kernel
private theorem line18_1440 : batch plan18 1440 4 = true := by decide +kernel
private theorem line18_1444 : batch plan18 1444 4 = true := by decide +kernel
private theorem line18_1448 : batch plan18 1448 4 = true := by decide +kernel
private theorem line18_1452 : batch plan18 1452 4 = true := by decide +kernel

theorem check18_25 : RangeOK plan18 1408 1456 :=
  (stitch (stitch (stitch (ofBatch line18_1408) (stitch (ofBatch line18_1412) (ofBatch line18_1416))) (stitch (ofBatch line18_1420) (stitch (ofBatch line18_1424) (ofBatch line18_1428)))) (stitch (stitch (ofBatch line18_1432) (stitch (ofBatch line18_1436) (ofBatch line18_1440))) (stitch (ofBatch line18_1444) (stitch (ofBatch line18_1448) (ofBatch line18_1452)))))

#print axioms SunPack.check18_25
end SunPack
