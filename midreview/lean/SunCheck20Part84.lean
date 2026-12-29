import SunThin20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_3560 : batch thin20 3560 4 = true := by decide +kernel
private theorem line20_3564 : batch thin20 3564 4 = true := by decide +kernel
private theorem line20_3568 : batch thin20 3568 4 = true := by decide +kernel
private theorem line20_3572 : batch thin20 3572 4 = true := by decide +kernel
private theorem line20_3576 : batch thin20 3576 4 = true := by decide +kernel
private theorem line20_3580 : batch thin20 3580 4 = true := by decide +kernel
private theorem line20_3584 : batch thin20 3584 4 = true := by decide +kernel
private theorem line20_3588 : batch thin20 3588 4 = true := by decide +kernel
private theorem line20_3592 : batch thin20 3592 4 = true := by decide +kernel
private theorem line20_3596 : batch thin20 3596 4 = true := by decide +kernel

theorem check20_84 : RangeOK thin20 3560 3600 :=
  (stitch (stitch (stitch (ofBatch line20_3560) (ofBatch line20_3564)) (stitch (ofBatch line20_3568) (stitch (ofBatch line20_3572) (ofBatch line20_3576)))) (stitch (stitch (ofBatch line20_3580) (ofBatch line20_3584)) (stitch (ofBatch line20_3588) (stitch (ofBatch line20_3592) (ofBatch line20_3596)))))

#print axioms SunPack.check20_84
end SunPack
