import SunMasks17
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line17_1408 : batch plan17 1408 4 = true := by decide +kernel
private theorem line17_1412 : batch plan17 1412 4 = true := by decide +kernel
private theorem line17_1416 : batch plan17 1416 4 = true := by decide +kernel
private theorem line17_1420 : batch plan17 1420 4 = true := by decide +kernel
private theorem line17_1424 : batch plan17 1424 4 = true := by decide +kernel
private theorem line17_1428 : batch plan17 1428 4 = true := by decide +kernel
private theorem line17_1432 : batch plan17 1432 4 = true := by decide +kernel
private theorem line17_1436 : batch plan17 1436 4 = true := by decide +kernel
private theorem line17_1440 : batch plan17 1440 4 = true := by decide +kernel
private theorem line17_1444 : batch plan17 1444 4 = true := by decide +kernel
private theorem line17_1448 : batch plan17 1448 4 = true := by decide +kernel
private theorem line17_1452 : batch plan17 1452 4 = true := by decide +kernel

theorem check17_25 : RangeOK plan17 1408 1456 :=
  (stitch (stitch (stitch (ofBatch line17_1408) (stitch (ofBatch line17_1412) (ofBatch line17_1416))) (stitch (ofBatch line17_1420) (stitch (ofBatch line17_1424) (ofBatch line17_1428)))) (stitch (stitch (ofBatch line17_1432) (stitch (ofBatch line17_1436) (ofBatch line17_1440))) (stitch (ofBatch line17_1444) (stitch (ofBatch line17_1448) (ofBatch line17_1452)))))

#print axioms SunPack.check17_25
end SunPack
