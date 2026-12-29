import SunThin20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_2600 : batch thin20 2600 4 = true := by decide +kernel
private theorem line20_2604 : batch thin20 2604 4 = true := by decide +kernel
private theorem line20_2608 : batch thin20 2608 4 = true := by decide +kernel
private theorem line20_2612 : batch thin20 2612 4 = true := by decide +kernel
private theorem line20_2616 : batch thin20 2616 4 = true := by decide +kernel
private theorem line20_2620 : batch thin20 2620 4 = true := by decide +kernel
private theorem line20_2624 : batch thin20 2624 4 = true := by decide +kernel
private theorem line20_2628 : batch thin20 2628 4 = true := by decide +kernel
private theorem line20_2632 : batch thin20 2632 4 = true := by decide +kernel
private theorem line20_2636 : batch thin20 2636 4 = true := by decide +kernel

theorem check20_60 : RangeOK thin20 2600 2640 :=
  (stitch (stitch (stitch (ofBatch line20_2600) (ofBatch line20_2604)) (stitch (ofBatch line20_2608) (stitch (ofBatch line20_2612) (ofBatch line20_2616)))) (stitch (stitch (ofBatch line20_2620) (ofBatch line20_2624)) (stitch (ofBatch line20_2628) (stitch (ofBatch line20_2632) (ofBatch line20_2636)))))

#print axioms SunPack.check20_60
end SunPack
