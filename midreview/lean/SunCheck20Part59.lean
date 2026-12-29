import SunThin20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_2560 : batch thin20 2560 4 = true := by decide +kernel
private theorem line20_2564 : batch thin20 2564 4 = true := by decide +kernel
private theorem line20_2568 : batch thin20 2568 4 = true := by decide +kernel
private theorem line20_2572 : batch thin20 2572 4 = true := by decide +kernel
private theorem line20_2576 : batch thin20 2576 4 = true := by decide +kernel
private theorem line20_2580 : batch thin20 2580 4 = true := by decide +kernel
private theorem line20_2584 : batch thin20 2584 4 = true := by decide +kernel
private theorem line20_2588 : batch thin20 2588 4 = true := by decide +kernel
private theorem line20_2592 : batch thin20 2592 4 = true := by decide +kernel
private theorem line20_2596 : batch thin20 2596 4 = true := by decide +kernel

theorem check20_59 : RangeOK thin20 2560 2600 :=
  (stitch (stitch (stitch (ofBatch line20_2560) (ofBatch line20_2564)) (stitch (ofBatch line20_2568) (stitch (ofBatch line20_2572) (ofBatch line20_2576)))) (stitch (stitch (ofBatch line20_2580) (ofBatch line20_2584)) (stitch (ofBatch line20_2588) (stitch (ofBatch line20_2592) (ofBatch line20_2596)))))

#print axioms SunPack.check20_59
end SunPack
