import SunThin20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_3320 : batch thin20 3320 4 = true := by decide +kernel
private theorem line20_3324 : batch thin20 3324 4 = true := by decide +kernel
private theorem line20_3328 : batch thin20 3328 4 = true := by decide +kernel
private theorem line20_3332 : batch thin20 3332 4 = true := by decide +kernel
private theorem line20_3336 : batch thin20 3336 4 = true := by decide +kernel
private theorem line20_3340 : batch thin20 3340 4 = true := by decide +kernel
private theorem line20_3344 : batch thin20 3344 4 = true := by decide +kernel
private theorem line20_3348 : batch thin20 3348 4 = true := by decide +kernel
private theorem line20_3352 : batch thin20 3352 4 = true := by decide +kernel
private theorem line20_3356 : batch thin20 3356 4 = true := by decide +kernel

theorem check20_78 : RangeOK thin20 3320 3360 :=
  (stitch (stitch (stitch (ofBatch line20_3320) (ofBatch line20_3324)) (stitch (ofBatch line20_3328) (stitch (ofBatch line20_3332) (ofBatch line20_3336)))) (stitch (stitch (ofBatch line20_3340) (ofBatch line20_3344)) (stitch (ofBatch line20_3348) (stitch (ofBatch line20_3352) (ofBatch line20_3356)))))

#print axioms SunPack.check20_78
end SunPack
