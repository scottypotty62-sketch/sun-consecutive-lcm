import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_3172 : batch plan19 3172 3 = true := by decide +kernel
private theorem line19_3175 : batch plan19 3175 3 = true := by decide +kernel
private theorem line19_3178 : batch plan19 3178 3 = true := by decide +kernel
private theorem line19_3181 : batch plan19 3181 3 = true := by decide +kernel
private theorem line19_3184 : batch plan19 3184 3 = true := by decide +kernel
private theorem line19_3187 : batch plan19 3187 3 = true := by decide +kernel
private theorem line19_3190 : batch plan19 3190 3 = true := by decide +kernel
private theorem line19_3193 : batch plan19 3193 3 = true := by decide +kernel
private theorem line19_3196 : batch plan19 3196 3 = true := by decide +kernel
private theorem line19_3199 : batch plan19 3199 3 = true := by decide +kernel
private theorem line19_3202 : batch plan19 3202 3 = true := by decide +kernel
private theorem line19_3205 : batch plan19 3205 3 = true := by decide +kernel

theorem check19_82 : RangeOK plan19 3172 3208 :=
  (stitch (stitch (stitch (ofBatch line19_3172) (stitch (ofBatch line19_3175) (ofBatch line19_3178))) (stitch (ofBatch line19_3181) (stitch (ofBatch line19_3184) (ofBatch line19_3187)))) (stitch (stitch (ofBatch line19_3190) (stitch (ofBatch line19_3193) (ofBatch line19_3196))) (stitch (ofBatch line19_3199) (stitch (ofBatch line19_3202) (ofBatch line19_3205)))))

#print axioms SunPack.check19_82
end SunPack
