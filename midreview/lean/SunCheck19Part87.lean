import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_3352 : batch plan19 3352 3 = true := by decide +kernel
private theorem line19_3355 : batch plan19 3355 3 = true := by decide +kernel
private theorem line19_3358 : batch plan19 3358 3 = true := by decide +kernel
private theorem line19_3361 : batch plan19 3361 3 = true := by decide +kernel
private theorem line19_3364 : batch plan19 3364 3 = true := by decide +kernel
private theorem line19_3367 : batch plan19 3367 3 = true := by decide +kernel
private theorem line19_3370 : batch plan19 3370 3 = true := by decide +kernel
private theorem line19_3373 : batch plan19 3373 3 = true := by decide +kernel
private theorem line19_3376 : batch plan19 3376 3 = true := by decide +kernel
private theorem line19_3379 : batch plan19 3379 3 = true := by decide +kernel
private theorem line19_3382 : batch plan19 3382 3 = true := by decide +kernel
private theorem line19_3385 : batch plan19 3385 3 = true := by decide +kernel

theorem check19_87 : RangeOK plan19 3352 3388 :=
  (stitch (stitch (stitch (ofBatch line19_3352) (stitch (ofBatch line19_3355) (ofBatch line19_3358))) (stitch (ofBatch line19_3361) (stitch (ofBatch line19_3364) (ofBatch line19_3367)))) (stitch (stitch (ofBatch line19_3370) (stitch (ofBatch line19_3373) (ofBatch line19_3376))) (stitch (ofBatch line19_3379) (stitch (ofBatch line19_3382) (ofBatch line19_3385)))))

#print axioms SunPack.check19_87
end SunPack
