import SunThin20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_3240 : batch thin20 3240 4 = true := by decide +kernel
private theorem line20_3244 : batch thin20 3244 4 = true := by decide +kernel
private theorem line20_3248 : batch thin20 3248 4 = true := by decide +kernel
private theorem line20_3252 : batch thin20 3252 4 = true := by decide +kernel
private theorem line20_3256 : batch thin20 3256 4 = true := by decide +kernel
private theorem line20_3260 : batch thin20 3260 4 = true := by decide +kernel
private theorem line20_3264 : batch thin20 3264 4 = true := by decide +kernel
private theorem line20_3268 : batch thin20 3268 4 = true := by decide +kernel
private theorem line20_3272 : batch thin20 3272 4 = true := by decide +kernel
private theorem line20_3276 : batch thin20 3276 4 = true := by decide +kernel

theorem check20_76 : RangeOK thin20 3240 3280 :=
  (stitch (stitch (stitch (ofBatch line20_3240) (ofBatch line20_3244)) (stitch (ofBatch line20_3248) (stitch (ofBatch line20_3252) (ofBatch line20_3256)))) (stitch (stitch (ofBatch line20_3260) (ofBatch line20_3264)) (stitch (ofBatch line20_3268) (stitch (ofBatch line20_3272) (ofBatch line20_3276)))))

#print axioms SunPack.check20_76
end SunPack
