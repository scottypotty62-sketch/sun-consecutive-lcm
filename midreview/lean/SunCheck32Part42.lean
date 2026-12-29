import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line32_2480 : batch plan32 2480 4 = true := by decide +kernel
private theorem line32_2484 : batch plan32 2484 4 = true := by decide +kernel
private theorem line32_2488 : batch plan32 2488 4 = true := by decide +kernel
private theorem line32_2492 : batch plan32 2492 4 = true := by decide +kernel
private theorem line32_2496 : batch plan32 2496 4 = true := by decide +kernel
private theorem line32_2500 : batch plan32 2500 4 = true := by decide +kernel
private theorem line32_2504 : batch plan32 2504 4 = true := by decide +kernel
private theorem line32_2508 : batch plan32 2508 4 = true := by decide +kernel
private theorem line32_2512 : batch plan32 2512 4 = true := by decide +kernel
private theorem line32_2516 : batch plan32 2516 4 = true := by decide +kernel
private theorem line32_2520 : batch plan32 2520 4 = true := by decide +kernel
private theorem line32_2524 : batch plan32 2524 4 = true := by decide +kernel

theorem check32_42 : RangeOK plan32 2480 2528 :=
  (stitch (stitch (stitch (ofBatch line32_2480) (stitch (ofBatch line32_2484) (ofBatch line32_2488))) (stitch (ofBatch line32_2492) (stitch (ofBatch line32_2496) (ofBatch line32_2500)))) (stitch (stitch (ofBatch line32_2504) (stitch (ofBatch line32_2508) (ofBatch line32_2512))) (stitch (ofBatch line32_2516) (stitch (ofBatch line32_2520) (ofBatch line32_2524)))))

#print axioms SunPack.check32_42
end SunPack
