import SunMasks18
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line18_1312 : batch plan18 1312 4 = true := by decide +kernel
private theorem line18_1316 : batch plan18 1316 4 = true := by decide +kernel
private theorem line18_1320 : batch plan18 1320 4 = true := by decide +kernel
private theorem line18_1324 : batch plan18 1324 4 = true := by decide +kernel
private theorem line18_1328 : batch plan18 1328 4 = true := by decide +kernel
private theorem line18_1332 : batch plan18 1332 4 = true := by decide +kernel
private theorem line18_1336 : batch plan18 1336 4 = true := by decide +kernel
private theorem line18_1340 : batch plan18 1340 4 = true := by decide +kernel
private theorem line18_1344 : batch plan18 1344 4 = true := by decide +kernel
private theorem line18_1348 : batch plan18 1348 4 = true := by decide +kernel
private theorem line18_1352 : batch plan18 1352 4 = true := by decide +kernel
private theorem line18_1356 : batch plan18 1356 4 = true := by decide +kernel

theorem check18_23 : RangeOK plan18 1312 1360 :=
  (stitch (stitch (stitch (ofBatch line18_1312) (stitch (ofBatch line18_1316) (ofBatch line18_1320))) (stitch (ofBatch line18_1324) (stitch (ofBatch line18_1328) (ofBatch line18_1332)))) (stitch (stitch (ofBatch line18_1336) (stitch (ofBatch line18_1340) (ofBatch line18_1344))) (stitch (ofBatch line18_1348) (stitch (ofBatch line18_1352) (ofBatch line18_1356)))))

#print axioms SunPack.check18_23
end SunPack
