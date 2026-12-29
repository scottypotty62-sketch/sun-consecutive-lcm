import SunMasks17weak
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line17weak_352 : batch plan17weak 352 4 = true := by decide +kernel
private theorem line17weak_356 : batch plan17weak 356 4 = true := by decide +kernel
private theorem line17weak_360 : batch plan17weak 360 4 = true := by decide +kernel
private theorem line17weak_364 : batch plan17weak 364 4 = true := by decide +kernel
private theorem line17weak_368 : batch plan17weak 368 4 = true := by decide +kernel
private theorem line17weak_372 : batch plan17weak 372 4 = true := by decide +kernel
private theorem line17weak_376 : batch plan17weak 376 4 = true := by decide +kernel
private theorem line17weak_380 : batch plan17weak 380 4 = true := by decide +kernel
private theorem line17weak_384 : batch plan17weak 384 4 = true := by decide +kernel
private theorem line17weak_388 : batch plan17weak 388 4 = true := by decide +kernel
private theorem line17weak_392 : batch plan17weak 392 4 = true := by decide +kernel
private theorem line17weak_396 : batch plan17weak 396 4 = true := by decide +kernel

theorem check17weak_3 : RangeOK plan17weak 352 400 :=
  (stitch (stitch (stitch (ofBatch line17weak_352) (stitch (ofBatch line17weak_356) (ofBatch line17weak_360))) (stitch (ofBatch line17weak_364) (stitch (ofBatch line17weak_368) (ofBatch line17weak_372)))) (stitch (stitch (ofBatch line17weak_376) (stitch (ofBatch line17weak_380) (ofBatch line17weak_384))) (stitch (ofBatch line17weak_388) (stitch (ofBatch line17weak_392) (ofBatch line17weak_396)))))

#print axioms SunPack.check17weak_3
end SunPack
