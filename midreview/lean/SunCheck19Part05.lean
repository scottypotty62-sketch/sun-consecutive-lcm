import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_400 : batch plan19 400 3 = true := by decide +kernel
private theorem line19_403 : batch plan19 403 3 = true := by decide +kernel
private theorem line19_406 : batch plan19 406 3 = true := by decide +kernel
private theorem line19_409 : batch plan19 409 3 = true := by decide +kernel
private theorem line19_412 : batch plan19 412 3 = true := by decide +kernel
private theorem line19_415 : batch plan19 415 3 = true := by decide +kernel
private theorem line19_418 : batch plan19 418 3 = true := by decide +kernel
private theorem line19_421 : batch plan19 421 3 = true := by decide +kernel
private theorem line19_424 : batch plan19 424 3 = true := by decide +kernel
private theorem line19_427 : batch plan19 427 3 = true := by decide +kernel
private theorem line19_430 : batch plan19 430 3 = true := by decide +kernel
private theorem line19_433 : batch plan19 433 3 = true := by decide +kernel

theorem check19_5 : RangeOK plan19 400 436 :=
  (stitch (stitch (stitch (ofBatch line19_400) (stitch (ofBatch line19_403) (ofBatch line19_406))) (stitch (ofBatch line19_409) (stitch (ofBatch line19_412) (ofBatch line19_415)))) (stitch (stitch (ofBatch line19_418) (stitch (ofBatch line19_421) (ofBatch line19_424))) (stitch (ofBatch line19_427) (stitch (ofBatch line19_430) (ofBatch line19_433)))))

#print axioms SunPack.check19_5
end SunPack
