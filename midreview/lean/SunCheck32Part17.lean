import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line32_1280 : batch plan32 1280 4 = true := by decide +kernel
private theorem line32_1284 : batch plan32 1284 4 = true := by decide +kernel
private theorem line32_1288 : batch plan32 1288 4 = true := by decide +kernel
private theorem line32_1292 : batch plan32 1292 4 = true := by decide +kernel
private theorem line32_1296 : batch plan32 1296 4 = true := by decide +kernel
private theorem line32_1300 : batch plan32 1300 4 = true := by decide +kernel
private theorem line32_1304 : batch plan32 1304 4 = true := by decide +kernel
private theorem line32_1308 : batch plan32 1308 4 = true := by decide +kernel
private theorem line32_1312 : batch plan32 1312 4 = true := by decide +kernel
private theorem line32_1316 : batch plan32 1316 4 = true := by decide +kernel
private theorem line32_1320 : batch plan32 1320 4 = true := by decide +kernel
private theorem line32_1324 : batch plan32 1324 4 = true := by decide +kernel

theorem check32_17 : RangeOK plan32 1280 1328 :=
  (stitch (stitch (stitch (ofBatch line32_1280) (stitch (ofBatch line32_1284) (ofBatch line32_1288))) (stitch (ofBatch line32_1292) (stitch (ofBatch line32_1296) (ofBatch line32_1300)))) (stitch (stitch (ofBatch line32_1304) (stitch (ofBatch line32_1308) (ofBatch line32_1312))) (stitch (ofBatch line32_1316) (stitch (ofBatch line32_1320) (ofBatch line32_1324)))))

#print axioms SunPack.check32_17
end SunPack
