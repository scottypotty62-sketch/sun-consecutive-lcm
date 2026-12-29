import SunMasks18
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line18_352 : batch plan18 352 4 = true := by decide +kernel
private theorem line18_356 : batch plan18 356 4 = true := by decide +kernel
private theorem line18_360 : batch plan18 360 4 = true := by decide +kernel
private theorem line18_364 : batch plan18 364 4 = true := by decide +kernel
private theorem line18_368 : batch plan18 368 4 = true := by decide +kernel
private theorem line18_372 : batch plan18 372 4 = true := by decide +kernel
private theorem line18_376 : batch plan18 376 4 = true := by decide +kernel
private theorem line18_380 : batch plan18 380 4 = true := by decide +kernel
private theorem line18_384 : batch plan18 384 4 = true := by decide +kernel
private theorem line18_388 : batch plan18 388 4 = true := by decide +kernel
private theorem line18_392 : batch plan18 392 4 = true := by decide +kernel
private theorem line18_396 : batch plan18 396 4 = true := by decide +kernel

theorem check18_3 : RangeOK plan18 352 400 :=
  (stitch (stitch (stitch (ofBatch line18_352) (stitch (ofBatch line18_356) (ofBatch line18_360))) (stitch (ofBatch line18_364) (stitch (ofBatch line18_368) (ofBatch line18_372)))) (stitch (stitch (ofBatch line18_376) (stitch (ofBatch line18_380) (ofBatch line18_384))) (stitch (ofBatch line18_388) (stitch (ofBatch line18_392) (ofBatch line18_396)))))

#print axioms SunPack.check18_3
end SunPack
