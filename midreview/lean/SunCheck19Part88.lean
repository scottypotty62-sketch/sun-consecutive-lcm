import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_3388 : batch plan19 3388 3 = true := by decide +kernel
private theorem line19_3391 : batch plan19 3391 3 = true := by decide +kernel
private theorem line19_3394 : batch plan19 3394 3 = true := by decide +kernel
private theorem line19_3397 : batch plan19 3397 3 = true := by decide +kernel
private theorem line19_3400 : batch plan19 3400 3 = true := by decide +kernel
private theorem line19_3403 : batch plan19 3403 3 = true := by decide +kernel
private theorem line19_3406 : batch plan19 3406 3 = true := by decide +kernel
private theorem line19_3409 : batch plan19 3409 3 = true := by decide +kernel
private theorem line19_3412 : batch plan19 3412 3 = true := by decide +kernel
private theorem line19_3415 : batch plan19 3415 3 = true := by decide +kernel
private theorem line19_3418 : batch plan19 3418 3 = true := by decide +kernel
private theorem line19_3421 : batch plan19 3421 3 = true := by decide +kernel

theorem check19_88 : RangeOK plan19 3388 3424 :=
  (stitch (stitch (stitch (ofBatch line19_3388) (stitch (ofBatch line19_3391) (ofBatch line19_3394))) (stitch (ofBatch line19_3397) (stitch (ofBatch line19_3400) (ofBatch line19_3403)))) (stitch (stitch (ofBatch line19_3406) (stitch (ofBatch line19_3409) (ofBatch line19_3412))) (stitch (ofBatch line19_3415) (stitch (ofBatch line19_3418) (ofBatch line19_3421)))))

#print axioms SunPack.check19_88
end SunPack
