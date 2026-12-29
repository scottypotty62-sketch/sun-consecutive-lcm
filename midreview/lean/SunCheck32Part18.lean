import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line32_1328 : batch plan32 1328 4 = true := by decide +kernel
private theorem line32_1332 : batch plan32 1332 4 = true := by decide +kernel
private theorem line32_1336 : batch plan32 1336 4 = true := by decide +kernel
private theorem line32_1340 : batch plan32 1340 4 = true := by decide +kernel
private theorem line32_1344 : batch plan32 1344 4 = true := by decide +kernel
private theorem line32_1348 : batch plan32 1348 4 = true := by decide +kernel
private theorem line32_1352 : batch plan32 1352 4 = true := by decide +kernel
private theorem line32_1356 : batch plan32 1356 4 = true := by decide +kernel
private theorem line32_1360 : batch plan32 1360 4 = true := by decide +kernel
private theorem line32_1364 : batch plan32 1364 4 = true := by decide +kernel
private theorem line32_1368 : batch plan32 1368 4 = true := by decide +kernel
private theorem line32_1372 : batch plan32 1372 4 = true := by decide +kernel

theorem check32_18 : RangeOK plan32 1328 1376 :=
  (stitch (stitch (stitch (ofBatch line32_1328) (stitch (ofBatch line32_1332) (ofBatch line32_1336))) (stitch (ofBatch line32_1340) (stitch (ofBatch line32_1344) (ofBatch line32_1348)))) (stitch (stitch (ofBatch line32_1352) (stitch (ofBatch line32_1356) (ofBatch line32_1360))) (stitch (ofBatch line32_1364) (stitch (ofBatch line32_1368) (ofBatch line32_1372)))))

#print axioms SunPack.check32_18
end SunPack
