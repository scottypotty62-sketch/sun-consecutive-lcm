import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line32_2528 : batch plan32 2528 4 = true := by decide +kernel
private theorem line32_2532 : batch plan32 2532 4 = true := by decide +kernel
private theorem line32_2536 : batch plan32 2536 4 = true := by decide +kernel
private theorem line32_2540 : batch plan32 2540 4 = true := by decide +kernel
private theorem line32_2544 : batch plan32 2544 4 = true := by decide +kernel
private theorem line32_2548 : batch plan32 2548 4 = true := by decide +kernel
private theorem line32_2552 : batch plan32 2552 4 = true := by decide +kernel
private theorem line32_2556 : batch plan32 2556 4 = true := by decide +kernel
private theorem line32_2560 : batch plan32 2560 4 = true := by decide +kernel
private theorem line32_2564 : batch plan32 2564 4 = true := by decide +kernel
private theorem line32_2568 : batch plan32 2568 4 = true := by decide +kernel
private theorem line32_2572 : batch plan32 2572 4 = true := by decide +kernel

theorem check32_43 : RangeOK plan32 2528 2576 :=
  (stitch (stitch (stitch (ofBatch line32_2528) (stitch (ofBatch line32_2532) (ofBatch line32_2536))) (stitch (ofBatch line32_2540) (stitch (ofBatch line32_2544) (ofBatch line32_2548)))) (stitch (stitch (ofBatch line32_2552) (stitch (ofBatch line32_2556) (ofBatch line32_2560))) (stitch (ofBatch line32_2564) (stitch (ofBatch line32_2568) (ofBatch line32_2572)))))

#print axioms SunPack.check32_43
end SunPack
