import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_2632 : batch plan19 2632 3 = true := by decide +kernel
private theorem line19_2635 : batch plan19 2635 3 = true := by decide +kernel
private theorem line19_2638 : batch plan19 2638 3 = true := by decide +kernel
private theorem line19_2641 : batch plan19 2641 3 = true := by decide +kernel
private theorem line19_2644 : batch plan19 2644 3 = true := by decide +kernel
private theorem line19_2647 : batch plan19 2647 3 = true := by decide +kernel
private theorem line19_2650 : batch plan19 2650 3 = true := by decide +kernel
private theorem line19_2653 : batch plan19 2653 3 = true := by decide +kernel
private theorem line19_2656 : batch plan19 2656 3 = true := by decide +kernel
private theorem line19_2659 : batch plan19 2659 3 = true := by decide +kernel
private theorem line19_2662 : batch plan19 2662 3 = true := by decide +kernel
private theorem line19_2665 : batch plan19 2665 3 = true := by decide +kernel

theorem check19_67 : RangeOK plan19 2632 2668 :=
  (stitch (stitch (stitch (ofBatch line19_2632) (stitch (ofBatch line19_2635) (ofBatch line19_2638))) (stitch (ofBatch line19_2641) (stitch (ofBatch line19_2644) (ofBatch line19_2647)))) (stitch (stitch (ofBatch line19_2650) (stitch (ofBatch line19_2653) (ofBatch line19_2656))) (stitch (ofBatch line19_2659) (stitch (ofBatch line19_2662) (ofBatch line19_2665)))))

#print axioms SunPack.check19_67
end SunPack
