import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_2560 : batch plan19 2560 3 = true := by decide +kernel
private theorem line19_2563 : batch plan19 2563 3 = true := by decide +kernel
private theorem line19_2566 : batch plan19 2566 3 = true := by decide +kernel
private theorem line19_2569 : batch plan19 2569 3 = true := by decide +kernel
private theorem line19_2572 : batch plan19 2572 3 = true := by decide +kernel
private theorem line19_2575 : batch plan19 2575 3 = true := by decide +kernel
private theorem line19_2578 : batch plan19 2578 3 = true := by decide +kernel
private theorem line19_2581 : batch plan19 2581 3 = true := by decide +kernel
private theorem line19_2584 : batch plan19 2584 3 = true := by decide +kernel
private theorem line19_2587 : batch plan19 2587 3 = true := by decide +kernel
private theorem line19_2590 : batch plan19 2590 3 = true := by decide +kernel
private theorem line19_2593 : batch plan19 2593 3 = true := by decide +kernel

theorem check19_65 : RangeOK plan19 2560 2596 :=
  (stitch (stitch (stitch (ofBatch line19_2560) (stitch (ofBatch line19_2563) (ofBatch line19_2566))) (stitch (ofBatch line19_2569) (stitch (ofBatch line19_2572) (ofBatch line19_2575)))) (stitch (stitch (ofBatch line19_2578) (stitch (ofBatch line19_2581) (ofBatch line19_2584))) (stitch (ofBatch line19_2587) (stitch (ofBatch line19_2590) (ofBatch line19_2593)))))

#print axioms SunPack.check19_65
end SunPack
