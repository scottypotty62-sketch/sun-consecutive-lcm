import SunThin20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_3520 : batch thin20 3520 4 = true := by decide +kernel
private theorem line20_3524 : batch thin20 3524 4 = true := by decide +kernel
private theorem line20_3528 : batch thin20 3528 4 = true := by decide +kernel
private theorem line20_3532 : batch thin20 3532 4 = true := by decide +kernel
private theorem line20_3536 : batch thin20 3536 4 = true := by decide +kernel
private theorem line20_3540 : batch thin20 3540 4 = true := by decide +kernel
private theorem line20_3544 : batch thin20 3544 4 = true := by decide +kernel
private theorem line20_3548 : batch thin20 3548 4 = true := by decide +kernel
private theorem line20_3552 : batch thin20 3552 4 = true := by decide +kernel
private theorem line20_3556 : batch thin20 3556 4 = true := by decide +kernel

theorem check20_83 : RangeOK thin20 3520 3560 :=
  (stitch (stitch (stitch (ofBatch line20_3520) (ofBatch line20_3524)) (stitch (ofBatch line20_3528) (stitch (ofBatch line20_3532) (ofBatch line20_3536)))) (stitch (stitch (ofBatch line20_3540) (ofBatch line20_3544)) (stitch (ofBatch line20_3548) (stitch (ofBatch line20_3552) (ofBatch line20_3556)))))

#print axioms SunPack.check20_83
end SunPack
