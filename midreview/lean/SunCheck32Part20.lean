import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line32_1424 : batch plan32 1424 4 = true := by decide +kernel
private theorem line32_1428 : batch plan32 1428 4 = true := by decide +kernel
private theorem line32_1432 : batch plan32 1432 4 = true := by decide +kernel
private theorem line32_1436 : batch plan32 1436 4 = true := by decide +kernel
private theorem line32_1440 : batch plan32 1440 4 = true := by decide +kernel
private theorem line32_1444 : batch plan32 1444 4 = true := by decide +kernel
private theorem line32_1448 : batch plan32 1448 4 = true := by decide +kernel
private theorem line32_1452 : batch plan32 1452 4 = true := by decide +kernel
private theorem line32_1456 : batch plan32 1456 4 = true := by decide +kernel
private theorem line32_1460 : batch plan32 1460 4 = true := by decide +kernel
private theorem line32_1464 : batch plan32 1464 4 = true := by decide +kernel
private theorem line32_1468 : batch plan32 1468 4 = true := by decide +kernel

theorem check32_20 : RangeOK plan32 1424 1472 :=
  (stitch (stitch (stitch (ofBatch line32_1424) (stitch (ofBatch line32_1428) (ofBatch line32_1432))) (stitch (ofBatch line32_1436) (stitch (ofBatch line32_1440) (ofBatch line32_1444)))) (stitch (stitch (ofBatch line32_1448) (stitch (ofBatch line32_1452) (ofBatch line32_1456))) (stitch (ofBatch line32_1460) (stitch (ofBatch line32_1464) (ofBatch line32_1468)))))

#print axioms SunPack.check32_20
end SunPack
