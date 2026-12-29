import SunThin20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_3400 : batch thin20 3400 4 = true := by decide +kernel
private theorem line20_3404 : batch thin20 3404 4 = true := by decide +kernel
private theorem line20_3408 : batch thin20 3408 4 = true := by decide +kernel
private theorem line20_3412 : batch thin20 3412 4 = true := by decide +kernel
private theorem line20_3416 : batch thin20 3416 4 = true := by decide +kernel
private theorem line20_3420 : batch thin20 3420 4 = true := by decide +kernel
private theorem line20_3424 : batch thin20 3424 4 = true := by decide +kernel
private theorem line20_3428 : batch thin20 3428 4 = true := by decide +kernel
private theorem line20_3432 : batch thin20 3432 4 = true := by decide +kernel
private theorem line20_3436 : batch thin20 3436 4 = true := by decide +kernel

theorem check20_80 : RangeOK thin20 3400 3440 :=
  (stitch (stitch (stitch (ofBatch line20_3400) (ofBatch line20_3404)) (stitch (ofBatch line20_3408) (stitch (ofBatch line20_3412) (ofBatch line20_3416)))) (stitch (stitch (ofBatch line20_3420) (ofBatch line20_3424)) (stitch (ofBatch line20_3428) (stitch (ofBatch line20_3432) (ofBatch line20_3436)))))

#print axioms SunPack.check20_80
end SunPack
