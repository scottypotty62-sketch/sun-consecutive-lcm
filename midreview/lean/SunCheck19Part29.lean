import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_1264 : batch plan19 1264 3 = true := by decide +kernel
private theorem line19_1267 : batch plan19 1267 3 = true := by decide +kernel
private theorem line19_1270 : batch plan19 1270 3 = true := by decide +kernel
private theorem line19_1273 : batch plan19 1273 3 = true := by decide +kernel
private theorem line19_1276 : batch plan19 1276 3 = true := by decide +kernel
private theorem line19_1279 : batch plan19 1279 3 = true := by decide +kernel
private theorem line19_1282 : batch plan19 1282 3 = true := by decide +kernel
private theorem line19_1285 : batch plan19 1285 3 = true := by decide +kernel
private theorem line19_1288 : batch plan19 1288 3 = true := by decide +kernel
private theorem line19_1291 : batch plan19 1291 3 = true := by decide +kernel
private theorem line19_1294 : batch plan19 1294 3 = true := by decide +kernel
private theorem line19_1297 : batch plan19 1297 3 = true := by decide +kernel

theorem check19_29 : RangeOK plan19 1264 1300 :=
  (stitch (stitch (stitch (ofBatch line19_1264) (stitch (ofBatch line19_1267) (ofBatch line19_1270))) (stitch (ofBatch line19_1273) (stitch (ofBatch line19_1276) (ofBatch line19_1279)))) (stitch (stitch (ofBatch line19_1282) (stitch (ofBatch line19_1285) (ofBatch line19_1288))) (stitch (ofBatch line19_1291) (stitch (ofBatch line19_1294) (ofBatch line19_1297)))))

#print axioms SunPack.check19_29
end SunPack
