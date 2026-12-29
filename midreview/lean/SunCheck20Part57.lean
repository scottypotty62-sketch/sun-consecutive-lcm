import SunThin20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_2480 : batch thin20 2480 4 = true := by decide +kernel
private theorem line20_2484 : batch thin20 2484 4 = true := by decide +kernel
private theorem line20_2488 : batch thin20 2488 4 = true := by decide +kernel
private theorem line20_2492 : batch thin20 2492 4 = true := by decide +kernel
private theorem line20_2496 : batch thin20 2496 4 = true := by decide +kernel
private theorem line20_2500 : batch thin20 2500 4 = true := by decide +kernel
private theorem line20_2504 : batch thin20 2504 4 = true := by decide +kernel
private theorem line20_2508 : batch thin20 2508 4 = true := by decide +kernel
private theorem line20_2512 : batch thin20 2512 4 = true := by decide +kernel
private theorem line20_2516 : batch thin20 2516 4 = true := by decide +kernel

theorem check20_57 : RangeOK thin20 2480 2520 :=
  (stitch (stitch (stitch (ofBatch line20_2480) (ofBatch line20_2484)) (stitch (ofBatch line20_2488) (stitch (ofBatch line20_2492) (ofBatch line20_2496)))) (stitch (stitch (ofBatch line20_2500) (ofBatch line20_2504)) (stitch (ofBatch line20_2508) (stitch (ofBatch line20_2512) (ofBatch line20_2516)))))

#print axioms SunPack.check20_57
end SunPack
