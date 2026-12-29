import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_364 : batch plan19 364 3 = true := by decide +kernel
private theorem line19_367 : batch plan19 367 3 = true := by decide +kernel
private theorem line19_370 : batch plan19 370 3 = true := by decide +kernel
private theorem line19_373 : batch plan19 373 3 = true := by decide +kernel
private theorem line19_376 : batch plan19 376 3 = true := by decide +kernel
private theorem line19_379 : batch plan19 379 3 = true := by decide +kernel
private theorem line19_382 : batch plan19 382 3 = true := by decide +kernel
private theorem line19_385 : batch plan19 385 3 = true := by decide +kernel
private theorem line19_388 : batch plan19 388 3 = true := by decide +kernel
private theorem line19_391 : batch plan19 391 3 = true := by decide +kernel
private theorem line19_394 : batch plan19 394 3 = true := by decide +kernel
private theorem line19_397 : batch plan19 397 3 = true := by decide +kernel

theorem check19_4 : RangeOK plan19 364 400 :=
  (stitch (stitch (stitch (ofBatch line19_364) (stitch (ofBatch line19_367) (ofBatch line19_370))) (stitch (ofBatch line19_373) (stitch (ofBatch line19_376) (ofBatch line19_379)))) (stitch (stitch (ofBatch line19_382) (stitch (ofBatch line19_385) (ofBatch line19_388))) (stitch (ofBatch line19_391) (stitch (ofBatch line19_394) (ofBatch line19_397)))))

#print axioms SunPack.check19_4
end SunPack
