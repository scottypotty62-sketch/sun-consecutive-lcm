import SunMasks17
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line17_1312 : batch plan17 1312 4 = true := by decide +kernel
private theorem line17_1316 : batch plan17 1316 4 = true := by decide +kernel
private theorem line17_1320 : batch plan17 1320 4 = true := by decide +kernel
private theorem line17_1324 : batch plan17 1324 4 = true := by decide +kernel
private theorem line17_1328 : batch plan17 1328 4 = true := by decide +kernel
private theorem line17_1332 : batch plan17 1332 4 = true := by decide +kernel
private theorem line17_1336 : batch plan17 1336 4 = true := by decide +kernel
private theorem line17_1340 : batch plan17 1340 4 = true := by decide +kernel
private theorem line17_1344 : batch plan17 1344 4 = true := by decide +kernel
private theorem line17_1348 : batch plan17 1348 4 = true := by decide +kernel
private theorem line17_1352 : batch plan17 1352 4 = true := by decide +kernel
private theorem line17_1356 : batch plan17 1356 4 = true := by decide +kernel

theorem check17_23 : RangeOK plan17 1312 1360 :=
  (stitch (stitch (stitch (ofBatch line17_1312) (stitch (ofBatch line17_1316) (ofBatch line17_1320))) (stitch (ofBatch line17_1324) (stitch (ofBatch line17_1328) (ofBatch line17_1332)))) (stitch (stitch (ofBatch line17_1336) (stitch (ofBatch line17_1340) (ofBatch line17_1344))) (stitch (ofBatch line17_1348) (stitch (ofBatch line17_1352) (ofBatch line17_1356)))))

#print axioms SunPack.check17_23
end SunPack
