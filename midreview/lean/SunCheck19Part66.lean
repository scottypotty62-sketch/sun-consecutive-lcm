import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_2596 : batch plan19 2596 3 = true := by decide +kernel
private theorem line19_2599 : batch plan19 2599 3 = true := by decide +kernel
private theorem line19_2602 : batch plan19 2602 3 = true := by decide +kernel
private theorem line19_2605 : batch plan19 2605 3 = true := by decide +kernel
private theorem line19_2608 : batch plan19 2608 3 = true := by decide +kernel
private theorem line19_2611 : batch plan19 2611 3 = true := by decide +kernel
private theorem line19_2614 : batch plan19 2614 3 = true := by decide +kernel
private theorem line19_2617 : batch plan19 2617 3 = true := by decide +kernel
private theorem line19_2620 : batch plan19 2620 3 = true := by decide +kernel
private theorem line19_2623 : batch plan19 2623 3 = true := by decide +kernel
private theorem line19_2626 : batch plan19 2626 3 = true := by decide +kernel
private theorem line19_2629 : batch plan19 2629 3 = true := by decide +kernel

theorem check19_66 : RangeOK plan19 2596 2632 :=
  (stitch (stitch (stitch (ofBatch line19_2596) (stitch (ofBatch line19_2599) (ofBatch line19_2602))) (stitch (ofBatch line19_2605) (stitch (ofBatch line19_2608) (ofBatch line19_2611)))) (stitch (stitch (ofBatch line19_2614) (stitch (ofBatch line19_2617) (ofBatch line19_2620))) (stitch (ofBatch line19_2623) (stitch (ofBatch line19_2626) (ofBatch line19_2629)))))

#print axioms SunPack.check19_66
end SunPack
