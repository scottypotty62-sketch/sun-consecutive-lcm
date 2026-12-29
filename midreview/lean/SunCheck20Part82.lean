import SunThin20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_3480 : batch thin20 3480 4 = true := by decide +kernel
private theorem line20_3484 : batch thin20 3484 4 = true := by decide +kernel
private theorem line20_3488 : batch thin20 3488 4 = true := by decide +kernel
private theorem line20_3492 : batch thin20 3492 4 = true := by decide +kernel
private theorem line20_3496 : batch thin20 3496 4 = true := by decide +kernel
private theorem line20_3500 : batch thin20 3500 4 = true := by decide +kernel
private theorem line20_3504 : batch thin20 3504 4 = true := by decide +kernel
private theorem line20_3508 : batch thin20 3508 4 = true := by decide +kernel
private theorem line20_3512 : batch thin20 3512 4 = true := by decide +kernel
private theorem line20_3516 : batch thin20 3516 4 = true := by decide +kernel

theorem check20_82 : RangeOK thin20 3480 3520 :=
  (stitch (stitch (stitch (ofBatch line20_3480) (ofBatch line20_3484)) (stitch (ofBatch line20_3488) (stitch (ofBatch line20_3492) (ofBatch line20_3496)))) (stitch (stitch (ofBatch line20_3500) (ofBatch line20_3504)) (stitch (ofBatch line20_3508) (stitch (ofBatch line20_3512) (ofBatch line20_3516)))))

#print axioms SunPack.check20_82
end SunPack
