import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line23_1408 : batch plan23 1408 4 = true := by decide +kernel
private theorem line23_1412 : batch plan23 1412 4 = true := by decide +kernel
private theorem line23_1416 : batch plan23 1416 4 = true := by decide +kernel
private theorem line23_1420 : batch plan23 1420 4 = true := by decide +kernel
private theorem line23_1424 : batch plan23 1424 4 = true := by decide +kernel
private theorem line23_1428 : batch plan23 1428 4 = true := by decide +kernel
private theorem line23_1432 : batch plan23 1432 4 = true := by decide +kernel
private theorem line23_1436 : batch plan23 1436 4 = true := by decide +kernel
private theorem line23_1440 : batch plan23 1440 4 = true := by decide +kernel
private theorem line23_1444 : batch plan23 1444 4 = true := by decide +kernel
private theorem line23_1448 : batch plan23 1448 4 = true := by decide +kernel
private theorem line23_1452 : batch plan23 1452 4 = true := by decide +kernel

theorem check23_25 : RangeOK plan23 1408 1456 :=
  (stitch (stitch (stitch (ofBatch line23_1408) (stitch (ofBatch line23_1412) (ofBatch line23_1416))) (stitch (ofBatch line23_1420) (stitch (ofBatch line23_1424) (ofBatch line23_1428)))) (stitch (stitch (ofBatch line23_1432) (stitch (ofBatch line23_1436) (ofBatch line23_1440))) (stitch (ofBatch line23_1444) (stitch (ofBatch line23_1448) (ofBatch line23_1452)))))

#print axioms SunPack.check23_25
end SunPack
