import SunMasks17
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line17_1264 : batch plan17 1264 4 = true := by decide +kernel
private theorem line17_1268 : batch plan17 1268 4 = true := by decide +kernel
private theorem line17_1272 : batch plan17 1272 4 = true := by decide +kernel
private theorem line17_1276 : batch plan17 1276 4 = true := by decide +kernel
private theorem line17_1280 : batch plan17 1280 4 = true := by decide +kernel
private theorem line17_1284 : batch plan17 1284 4 = true := by decide +kernel
private theorem line17_1288 : batch plan17 1288 4 = true := by decide +kernel
private theorem line17_1292 : batch plan17 1292 4 = true := by decide +kernel
private theorem line17_1296 : batch plan17 1296 4 = true := by decide +kernel
private theorem line17_1300 : batch plan17 1300 4 = true := by decide +kernel
private theorem line17_1304 : batch plan17 1304 4 = true := by decide +kernel
private theorem line17_1308 : batch plan17 1308 4 = true := by decide +kernel

theorem check17_22 : RangeOK plan17 1264 1312 :=
  (stitch (stitch (stitch (ofBatch line17_1264) (stitch (ofBatch line17_1268) (ofBatch line17_1272))) (stitch (ofBatch line17_1276) (stitch (ofBatch line17_1280) (ofBatch line17_1284)))) (stitch (stitch (ofBatch line17_1288) (stitch (ofBatch line17_1292) (ofBatch line17_1296))) (stitch (ofBatch line17_1300) (stitch (ofBatch line17_1304) (ofBatch line17_1308)))))

#print axioms SunPack.check17_22
end SunPack
