import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_1300 : batch plan19 1300 3 = true := by decide +kernel
private theorem line19_1303 : batch plan19 1303 3 = true := by decide +kernel
private theorem line19_1306 : batch plan19 1306 3 = true := by decide +kernel
private theorem line19_1309 : batch plan19 1309 3 = true := by decide +kernel
private theorem line19_1312 : batch plan19 1312 3 = true := by decide +kernel
private theorem line19_1315 : batch plan19 1315 3 = true := by decide +kernel
private theorem line19_1318 : batch plan19 1318 3 = true := by decide +kernel
private theorem line19_1321 : batch plan19 1321 3 = true := by decide +kernel
private theorem line19_1324 : batch plan19 1324 3 = true := by decide +kernel
private theorem line19_1327 : batch plan19 1327 3 = true := by decide +kernel
private theorem line19_1330 : batch plan19 1330 3 = true := by decide +kernel
private theorem line19_1333 : batch plan19 1333 3 = true := by decide +kernel

theorem check19_30 : RangeOK plan19 1300 1336 :=
  (stitch (stitch (stitch (ofBatch line19_1300) (stitch (ofBatch line19_1303) (ofBatch line19_1306))) (stitch (ofBatch line19_1309) (stitch (ofBatch line19_1312) (ofBatch line19_1315)))) (stitch (stitch (ofBatch line19_1318) (stitch (ofBatch line19_1321) (ofBatch line19_1324))) (stitch (ofBatch line19_1327) (stitch (ofBatch line19_1330) (ofBatch line19_1333)))))

#print axioms SunPack.check19_30
end SunPack
