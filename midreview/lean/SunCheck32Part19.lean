import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line32_1376 : batch plan32 1376 4 = true := by decide +kernel
private theorem line32_1380 : batch plan32 1380 4 = true := by decide +kernel
private theorem line32_1384 : batch plan32 1384 4 = true := by decide +kernel
private theorem line32_1388 : batch plan32 1388 4 = true := by decide +kernel
private theorem line32_1392 : batch plan32 1392 4 = true := by decide +kernel
private theorem line32_1396 : batch plan32 1396 4 = true := by decide +kernel
private theorem line32_1400 : batch plan32 1400 4 = true := by decide +kernel
private theorem line32_1404 : batch plan32 1404 4 = true := by decide +kernel
private theorem line32_1408 : batch plan32 1408 4 = true := by decide +kernel
private theorem line32_1412 : batch plan32 1412 4 = true := by decide +kernel
private theorem line32_1416 : batch plan32 1416 4 = true := by decide +kernel
private theorem line32_1420 : batch plan32 1420 4 = true := by decide +kernel

theorem check32_19 : RangeOK plan32 1376 1424 :=
  (stitch (stitch (stitch (ofBatch line32_1376) (stitch (ofBatch line32_1380) (ofBatch line32_1384))) (stitch (ofBatch line32_1388) (stitch (ofBatch line32_1392) (ofBatch line32_1396)))) (stitch (stitch (ofBatch line32_1400) (stitch (ofBatch line32_1404) (ofBatch line32_1408))) (stitch (ofBatch line32_1412) (stitch (ofBatch line32_1416) (ofBatch line32_1420)))))

#print axioms SunPack.check32_19
end SunPack
