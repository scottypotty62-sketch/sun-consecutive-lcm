import SunMasks17
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line17_352 : batch plan17 352 4 = true := by decide +kernel
private theorem line17_356 : batch plan17 356 4 = true := by decide +kernel
private theorem line17_360 : batch plan17 360 4 = true := by decide +kernel
private theorem line17_364 : batch plan17 364 4 = true := by decide +kernel
private theorem line17_368 : batch plan17 368 4 = true := by decide +kernel
private theorem line17_372 : batch plan17 372 4 = true := by decide +kernel
private theorem line17_376 : batch plan17 376 4 = true := by decide +kernel
private theorem line17_380 : batch plan17 380 4 = true := by decide +kernel
private theorem line17_384 : batch plan17 384 4 = true := by decide +kernel
private theorem line17_388 : batch plan17 388 4 = true := by decide +kernel
private theorem line17_392 : batch plan17 392 4 = true := by decide +kernel
private theorem line17_396 : batch plan17 396 4 = true := by decide +kernel

theorem check17_3 : RangeOK plan17 352 400 :=
  (stitch (stitch (stitch (ofBatch line17_352) (stitch (ofBatch line17_356) (ofBatch line17_360))) (stitch (ofBatch line17_364) (stitch (ofBatch line17_368) (ofBatch line17_372)))) (stitch (stitch (ofBatch line17_376) (stitch (ofBatch line17_380) (ofBatch line17_384))) (stitch (ofBatch line17_388) (stitch (ofBatch line17_392) (ofBatch line17_396)))))

#print axioms SunPack.check17_3
end SunPack
