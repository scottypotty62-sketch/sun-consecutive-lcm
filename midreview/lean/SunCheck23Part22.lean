import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line23_1264 : batch plan23 1264 4 = true := by decide +kernel
private theorem line23_1268 : batch plan23 1268 4 = true := by decide +kernel
private theorem line23_1272 : batch plan23 1272 4 = true := by decide +kernel
private theorem line23_1276 : batch plan23 1276 4 = true := by decide +kernel
private theorem line23_1280 : batch plan23 1280 4 = true := by decide +kernel
private theorem line23_1284 : batch plan23 1284 4 = true := by decide +kernel
private theorem line23_1288 : batch plan23 1288 4 = true := by decide +kernel
private theorem line23_1292 : batch plan23 1292 4 = true := by decide +kernel
private theorem line23_1296 : batch plan23 1296 4 = true := by decide +kernel
private theorem line23_1300 : batch plan23 1300 4 = true := by decide +kernel
private theorem line23_1304 : batch plan23 1304 4 = true := by decide +kernel
private theorem line23_1308 : batch plan23 1308 4 = true := by decide +kernel

theorem check23_22 : RangeOK plan23 1264 1312 :=
  (stitch (stitch (stitch (ofBatch line23_1264) (stitch (ofBatch line23_1268) (ofBatch line23_1272))) (stitch (ofBatch line23_1276) (stitch (ofBatch line23_1280) (ofBatch line23_1284)))) (stitch (stitch (ofBatch line23_1288) (stitch (ofBatch line23_1292) (ofBatch line23_1296))) (stitch (ofBatch line23_1300) (stitch (ofBatch line23_1304) (ofBatch line23_1308)))))

#print axioms SunPack.check23_22
end SunPack
