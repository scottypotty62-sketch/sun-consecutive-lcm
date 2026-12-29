import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line23_1312 : batch plan23 1312 4 = true := by decide +kernel
private theorem line23_1316 : batch plan23 1316 4 = true := by decide +kernel
private theorem line23_1320 : batch plan23 1320 4 = true := by decide +kernel
private theorem line23_1324 : batch plan23 1324 4 = true := by decide +kernel
private theorem line23_1328 : batch plan23 1328 4 = true := by decide +kernel
private theorem line23_1332 : batch plan23 1332 4 = true := by decide +kernel
private theorem line23_1336 : batch plan23 1336 4 = true := by decide +kernel
private theorem line23_1340 : batch plan23 1340 4 = true := by decide +kernel
private theorem line23_1344 : batch plan23 1344 4 = true := by decide +kernel
private theorem line23_1348 : batch plan23 1348 4 = true := by decide +kernel
private theorem line23_1352 : batch plan23 1352 4 = true := by decide +kernel
private theorem line23_1356 : batch plan23 1356 4 = true := by decide +kernel

theorem check23_23 : RangeOK plan23 1312 1360 :=
  (stitch (stitch (stitch (ofBatch line23_1312) (stitch (ofBatch line23_1316) (ofBatch line23_1320))) (stitch (ofBatch line23_1324) (stitch (ofBatch line23_1328) (ofBatch line23_1332)))) (stitch (stitch (ofBatch line23_1336) (stitch (ofBatch line23_1340) (ofBatch line23_1344))) (stitch (ofBatch line23_1348) (stitch (ofBatch line23_1352) (ofBatch line23_1356)))))

#print axioms SunPack.check23_23
end SunPack
