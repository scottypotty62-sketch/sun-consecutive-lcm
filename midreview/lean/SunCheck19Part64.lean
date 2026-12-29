import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_2524 : batch plan19 2524 3 = true := by decide +kernel
private theorem line19_2527 : batch plan19 2527 3 = true := by decide +kernel
private theorem line19_2530 : batch plan19 2530 3 = true := by decide +kernel
private theorem line19_2533 : batch plan19 2533 3 = true := by decide +kernel
private theorem line19_2536 : batch plan19 2536 3 = true := by decide +kernel
private theorem line19_2539 : batch plan19 2539 3 = true := by decide +kernel
private theorem line19_2542 : batch plan19 2542 3 = true := by decide +kernel
private theorem line19_2545 : batch plan19 2545 3 = true := by decide +kernel
private theorem line19_2548 : batch plan19 2548 3 = true := by decide +kernel
private theorem line19_2551 : batch plan19 2551 3 = true := by decide +kernel
private theorem line19_2554 : batch plan19 2554 3 = true := by decide +kernel
private theorem line19_2557 : batch plan19 2557 3 = true := by decide +kernel

theorem check19_64 : RangeOK plan19 2524 2560 :=
  (stitch (stitch (stitch (ofBatch line19_2524) (stitch (ofBatch line19_2527) (ofBatch line19_2530))) (stitch (ofBatch line19_2533) (stitch (ofBatch line19_2536) (ofBatch line19_2539)))) (stitch (stitch (ofBatch line19_2542) (stitch (ofBatch line19_2545) (ofBatch line19_2548))) (stitch (ofBatch line19_2551) (stitch (ofBatch line19_2554) (ofBatch line19_2557)))))

#print axioms SunPack.check19_64
end SunPack
