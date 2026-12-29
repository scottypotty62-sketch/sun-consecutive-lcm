import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line32_2384 : batch plan32 2384 4 = true := by decide +kernel
private theorem line32_2388 : batch plan32 2388 4 = true := by decide +kernel
private theorem line32_2392 : batch plan32 2392 4 = true := by decide +kernel
private theorem line32_2396 : batch plan32 2396 4 = true := by decide +kernel
private theorem line32_2400 : batch plan32 2400 4 = true := by decide +kernel
private theorem line32_2404 : batch plan32 2404 4 = true := by decide +kernel
private theorem line32_2408 : batch plan32 2408 4 = true := by decide +kernel
private theorem line32_2412 : batch plan32 2412 4 = true := by decide +kernel
private theorem line32_2416 : batch plan32 2416 4 = true := by decide +kernel
private theorem line32_2420 : batch plan32 2420 4 = true := by decide +kernel
private theorem line32_2424 : batch plan32 2424 4 = true := by decide +kernel
private theorem line32_2428 : batch plan32 2428 4 = true := by decide +kernel

theorem check32_40 : RangeOK plan32 2384 2432 :=
  (stitch (stitch (stitch (ofBatch line32_2384) (stitch (ofBatch line32_2388) (ofBatch line32_2392))) (stitch (ofBatch line32_2396) (stitch (ofBatch line32_2400) (ofBatch line32_2404)))) (stitch (stitch (ofBatch line32_2408) (stitch (ofBatch line32_2412) (ofBatch line32_2416))) (stitch (ofBatch line32_2420) (stitch (ofBatch line32_2424) (ofBatch line32_2428)))))

#print axioms SunPack.check32_40
end SunPack
