import SunMasks18
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line18_1264 : batch plan18 1264 4 = true := by decide +kernel
private theorem line18_1268 : batch plan18 1268 4 = true := by decide +kernel
private theorem line18_1272 : batch plan18 1272 4 = true := by decide +kernel
private theorem line18_1276 : batch plan18 1276 4 = true := by decide +kernel
private theorem line18_1280 : batch plan18 1280 4 = true := by decide +kernel
private theorem line18_1284 : batch plan18 1284 4 = true := by decide +kernel
private theorem line18_1288 : batch plan18 1288 4 = true := by decide +kernel
private theorem line18_1292 : batch plan18 1292 4 = true := by decide +kernel
private theorem line18_1296 : batch plan18 1296 4 = true := by decide +kernel
private theorem line18_1300 : batch plan18 1300 4 = true := by decide +kernel
private theorem line18_1304 : batch plan18 1304 4 = true := by decide +kernel
private theorem line18_1308 : batch plan18 1308 4 = true := by decide +kernel

theorem check18_22 : RangeOK plan18 1264 1312 :=
  (stitch (stitch (stitch (ofBatch line18_1264) (stitch (ofBatch line18_1268) (ofBatch line18_1272))) (stitch (ofBatch line18_1276) (stitch (ofBatch line18_1280) (ofBatch line18_1284)))) (stitch (stitch (ofBatch line18_1288) (stitch (ofBatch line18_1292) (ofBatch line18_1296))) (stitch (ofBatch line18_1300) (stitch (ofBatch line18_1304) (ofBatch line18_1308)))))

#print axioms SunPack.check18_22
end SunPack
