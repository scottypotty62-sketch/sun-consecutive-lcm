import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line23_352 : batch plan23 352 4 = true := by decide +kernel
private theorem line23_356 : batch plan23 356 4 = true := by decide +kernel
private theorem line23_360 : batch plan23 360 4 = true := by decide +kernel
private theorem line23_364 : batch plan23 364 4 = true := by decide +kernel
private theorem line23_368 : batch plan23 368 4 = true := by decide +kernel
private theorem line23_372 : batch plan23 372 4 = true := by decide +kernel
private theorem line23_376 : batch plan23 376 4 = true := by decide +kernel
private theorem line23_380 : batch plan23 380 4 = true := by decide +kernel
private theorem line23_384 : batch plan23 384 4 = true := by decide +kernel
private theorem line23_388 : batch plan23 388 4 = true := by decide +kernel
private theorem line23_392 : batch plan23 392 4 = true := by decide +kernel
private theorem line23_396 : batch plan23 396 4 = true := by decide +kernel

theorem check23_3 : RangeOK plan23 352 400 :=
  (stitch (stitch (stitch (ofBatch line23_352) (stitch (ofBatch line23_356) (ofBatch line23_360))) (stitch (ofBatch line23_364) (stitch (ofBatch line23_368) (ofBatch line23_372)))) (stitch (stitch (ofBatch line23_376) (stitch (ofBatch line23_380) (ofBatch line23_384))) (stitch (ofBatch line23_388) (stitch (ofBatch line23_392) (ofBatch line23_396)))))

#print axioms SunPack.check23_3
end SunPack
