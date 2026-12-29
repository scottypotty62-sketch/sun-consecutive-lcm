import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_3244 : batch plan19 3244 3 = true := by decide +kernel
private theorem line19_3247 : batch plan19 3247 3 = true := by decide +kernel
private theorem line19_3250 : batch plan19 3250 3 = true := by decide +kernel
private theorem line19_3253 : batch plan19 3253 3 = true := by decide +kernel
private theorem line19_3256 : batch plan19 3256 3 = true := by decide +kernel
private theorem line19_3259 : batch plan19 3259 3 = true := by decide +kernel
private theorem line19_3262 : batch plan19 3262 3 = true := by decide +kernel
private theorem line19_3265 : batch plan19 3265 3 = true := by decide +kernel
private theorem line19_3268 : batch plan19 3268 3 = true := by decide +kernel
private theorem line19_3271 : batch plan19 3271 3 = true := by decide +kernel
private theorem line19_3274 : batch plan19 3274 3 = true := by decide +kernel
private theorem line19_3277 : batch plan19 3277 3 = true := by decide +kernel

theorem check19_84 : RangeOK plan19 3244 3280 :=
  (stitch (stitch (stitch (ofBatch line19_3244) (stitch (ofBatch line19_3247) (ofBatch line19_3250))) (stitch (ofBatch line19_3253) (stitch (ofBatch line19_3256) (ofBatch line19_3259)))) (stitch (stitch (ofBatch line19_3262) (stitch (ofBatch line19_3265) (ofBatch line19_3268))) (stitch (ofBatch line19_3271) (stitch (ofBatch line19_3274) (ofBatch line19_3277)))))

#print axioms SunPack.check19_84
end SunPack
