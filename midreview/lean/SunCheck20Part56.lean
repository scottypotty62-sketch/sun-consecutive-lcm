import SunThin20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_2440 : batch thin20 2440 4 = true := by decide +kernel
private theorem line20_2444 : batch thin20 2444 4 = true := by decide +kernel
private theorem line20_2448 : batch thin20 2448 4 = true := by decide +kernel
private theorem line20_2452 : batch thin20 2452 4 = true := by decide +kernel
private theorem line20_2456 : batch thin20 2456 4 = true := by decide +kernel
private theorem line20_2460 : batch thin20 2460 4 = true := by decide +kernel
private theorem line20_2464 : batch thin20 2464 4 = true := by decide +kernel
private theorem line20_2468 : batch thin20 2468 4 = true := by decide +kernel
private theorem line20_2472 : batch thin20 2472 4 = true := by decide +kernel
private theorem line20_2476 : batch thin20 2476 4 = true := by decide +kernel

theorem check20_56 : RangeOK thin20 2440 2480 :=
  (stitch (stitch (stitch (ofBatch line20_2440) (ofBatch line20_2444)) (stitch (ofBatch line20_2448) (stitch (ofBatch line20_2452) (ofBatch line20_2456)))) (stitch (stitch (ofBatch line20_2460) (ofBatch line20_2464)) (stitch (ofBatch line20_2468) (stitch (ofBatch line20_2472) (ofBatch line20_2476)))))

#print axioms SunPack.check20_56
end SunPack
