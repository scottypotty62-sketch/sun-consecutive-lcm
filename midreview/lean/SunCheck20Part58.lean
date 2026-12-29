import SunThin20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_2520 : batch thin20 2520 4 = true := by decide +kernel
private theorem line20_2524 : batch thin20 2524 4 = true := by decide +kernel
private theorem line20_2528 : batch thin20 2528 4 = true := by decide +kernel
private theorem line20_2532 : batch thin20 2532 4 = true := by decide +kernel
private theorem line20_2536 : batch thin20 2536 4 = true := by decide +kernel
private theorem line20_2540 : batch thin20 2540 4 = true := by decide +kernel
private theorem line20_2544 : batch thin20 2544 4 = true := by decide +kernel
private theorem line20_2548 : batch thin20 2548 4 = true := by decide +kernel
private theorem line20_2552 : batch thin20 2552 4 = true := by decide +kernel
private theorem line20_2556 : batch thin20 2556 4 = true := by decide +kernel

theorem check20_58 : RangeOK thin20 2520 2560 :=
  (stitch (stitch (stitch (ofBatch line20_2520) (ofBatch line20_2524)) (stitch (ofBatch line20_2528) (stitch (ofBatch line20_2532) (ofBatch line20_2536)))) (stitch (stitch (ofBatch line20_2540) (ofBatch line20_2544)) (stitch (ofBatch line20_2548) (stitch (ofBatch line20_2552) (ofBatch line20_2556)))))

#print axioms SunPack.check20_58
end SunPack
