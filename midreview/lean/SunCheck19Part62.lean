import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_2452 : batch plan19 2452 3 = true := by decide +kernel
private theorem line19_2455 : batch plan19 2455 3 = true := by decide +kernel
private theorem line19_2458 : batch plan19 2458 3 = true := by decide +kernel
private theorem line19_2461 : batch plan19 2461 3 = true := by decide +kernel
private theorem line19_2464 : batch plan19 2464 3 = true := by decide +kernel
private theorem line19_2467 : batch plan19 2467 3 = true := by decide +kernel
private theorem line19_2470 : batch plan19 2470 3 = true := by decide +kernel
private theorem line19_2473 : batch plan19 2473 3 = true := by decide +kernel
private theorem line19_2476 : batch plan19 2476 3 = true := by decide +kernel
private theorem line19_2479 : batch plan19 2479 3 = true := by decide +kernel
private theorem line19_2482 : batch plan19 2482 3 = true := by decide +kernel
private theorem line19_2485 : batch plan19 2485 3 = true := by decide +kernel

theorem check19_62 : RangeOK plan19 2452 2488 :=
  (stitch (stitch (stitch (ofBatch line19_2452) (stitch (ofBatch line19_2455) (ofBatch line19_2458))) (stitch (ofBatch line19_2461) (stitch (ofBatch line19_2464) (ofBatch line19_2467)))) (stitch (stitch (ofBatch line19_2470) (stitch (ofBatch line19_2473) (ofBatch line19_2476))) (stitch (ofBatch line19_2479) (stitch (ofBatch line19_2482) (ofBatch line19_2485)))))

#print axioms SunPack.check19_62
end SunPack
