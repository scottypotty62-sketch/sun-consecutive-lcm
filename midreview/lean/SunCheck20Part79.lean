import SunThin20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_3360 : batch thin20 3360 4 = true := by decide +kernel
private theorem line20_3364 : batch thin20 3364 4 = true := by decide +kernel
private theorem line20_3368 : batch thin20 3368 4 = true := by decide +kernel
private theorem line20_3372 : batch thin20 3372 4 = true := by decide +kernel
private theorem line20_3376 : batch thin20 3376 4 = true := by decide +kernel
private theorem line20_3380 : batch thin20 3380 4 = true := by decide +kernel
private theorem line20_3384 : batch thin20 3384 4 = true := by decide +kernel
private theorem line20_3388 : batch thin20 3388 4 = true := by decide +kernel
private theorem line20_3392 : batch thin20 3392 4 = true := by decide +kernel
private theorem line20_3396 : batch thin20 3396 4 = true := by decide +kernel

theorem check20_79 : RangeOK thin20 3360 3400 :=
  (stitch (stitch (stitch (ofBatch line20_3360) (ofBatch line20_3364)) (stitch (ofBatch line20_3368) (stitch (ofBatch line20_3372) (ofBatch line20_3376)))) (stitch (stitch (ofBatch line20_3380) (ofBatch line20_3384)) (stitch (ofBatch line20_3388) (stitch (ofBatch line20_3392) (ofBatch line20_3396)))))

#print axioms SunPack.check20_79
end SunPack
