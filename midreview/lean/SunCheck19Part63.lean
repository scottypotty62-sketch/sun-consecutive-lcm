import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_2488 : batch plan19 2488 3 = true := by decide +kernel
private theorem line19_2491 : batch plan19 2491 3 = true := by decide +kernel
private theorem line19_2494 : batch plan19 2494 3 = true := by decide +kernel
private theorem line19_2497 : batch plan19 2497 3 = true := by decide +kernel
private theorem line19_2500 : batch plan19 2500 3 = true := by decide +kernel
private theorem line19_2503 : batch plan19 2503 3 = true := by decide +kernel
private theorem line19_2506 : batch plan19 2506 3 = true := by decide +kernel
private theorem line19_2509 : batch plan19 2509 3 = true := by decide +kernel
private theorem line19_2512 : batch plan19 2512 3 = true := by decide +kernel
private theorem line19_2515 : batch plan19 2515 3 = true := by decide +kernel
private theorem line19_2518 : batch plan19 2518 3 = true := by decide +kernel
private theorem line19_2521 : batch plan19 2521 3 = true := by decide +kernel

theorem check19_63 : RangeOK plan19 2488 2524 :=
  (stitch (stitch (stitch (ofBatch line19_2488) (stitch (ofBatch line19_2491) (ofBatch line19_2494))) (stitch (ofBatch line19_2497) (stitch (ofBatch line19_2500) (ofBatch line19_2503)))) (stitch (stitch (ofBatch line19_2506) (stitch (ofBatch line19_2509) (ofBatch line19_2512))) (stitch (ofBatch line19_2515) (stitch (ofBatch line19_2518) (ofBatch line19_2521)))))

#print axioms SunPack.check19_63
end SunPack
