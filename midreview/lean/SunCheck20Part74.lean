import SunThin20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_3160 : batch thin20 3160 4 = true := by decide +kernel
private theorem line20_3164 : batch thin20 3164 4 = true := by decide +kernel
private theorem line20_3168 : batch thin20 3168 4 = true := by decide +kernel
private theorem line20_3172 : batch thin20 3172 4 = true := by decide +kernel
private theorem line20_3176 : batch thin20 3176 4 = true := by decide +kernel
private theorem line20_3180 : batch thin20 3180 4 = true := by decide +kernel
private theorem line20_3184 : batch thin20 3184 4 = true := by decide +kernel
private theorem line20_3188 : batch thin20 3188 4 = true := by decide +kernel
private theorem line20_3192 : batch thin20 3192 4 = true := by decide +kernel
private theorem line20_3196 : batch thin20 3196 4 = true := by decide +kernel

theorem check20_74 : RangeOK thin20 3160 3200 :=
  (stitch (stitch (stitch (ofBatch line20_3160) (ofBatch line20_3164)) (stitch (ofBatch line20_3168) (stitch (ofBatch line20_3172) (ofBatch line20_3176)))) (stitch (stitch (ofBatch line20_3180) (ofBatch line20_3184)) (stitch (ofBatch line20_3188) (stitch (ofBatch line20_3192) (ofBatch line20_3196)))))

#print axioms SunPack.check20_74
end SunPack
