import SunThin20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_3440 : batch thin20 3440 4 = true := by decide +kernel
private theorem line20_3444 : batch thin20 3444 4 = true := by decide +kernel
private theorem line20_3448 : batch thin20 3448 4 = true := by decide +kernel
private theorem line20_3452 : batch thin20 3452 4 = true := by decide +kernel
private theorem line20_3456 : batch thin20 3456 4 = true := by decide +kernel
private theorem line20_3460 : batch thin20 3460 4 = true := by decide +kernel
private theorem line20_3464 : batch thin20 3464 4 = true := by decide +kernel
private theorem line20_3468 : batch thin20 3468 4 = true := by decide +kernel
private theorem line20_3472 : batch thin20 3472 4 = true := by decide +kernel
private theorem line20_3476 : batch thin20 3476 4 = true := by decide +kernel

theorem check20_81 : RangeOK thin20 3440 3480 :=
  (stitch (stitch (stitch (ofBatch line20_3440) (ofBatch line20_3444)) (stitch (ofBatch line20_3448) (stitch (ofBatch line20_3452) (ofBatch line20_3456)))) (stitch (stitch (ofBatch line20_3460) (ofBatch line20_3464)) (stitch (ofBatch line20_3468) (stitch (ofBatch line20_3472) (ofBatch line20_3476)))))

#print axioms SunPack.check20_81
end SunPack
