import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_3280 : batch plan19 3280 3 = true := by decide +kernel
private theorem line19_3283 : batch plan19 3283 3 = true := by decide +kernel
private theorem line19_3286 : batch plan19 3286 3 = true := by decide +kernel
private theorem line19_3289 : batch plan19 3289 3 = true := by decide +kernel
private theorem line19_3292 : batch plan19 3292 3 = true := by decide +kernel
private theorem line19_3295 : batch plan19 3295 3 = true := by decide +kernel
private theorem line19_3298 : batch plan19 3298 3 = true := by decide +kernel
private theorem line19_3301 : batch plan19 3301 3 = true := by decide +kernel
private theorem line19_3304 : batch plan19 3304 3 = true := by decide +kernel
private theorem line19_3307 : batch plan19 3307 3 = true := by decide +kernel
private theorem line19_3310 : batch plan19 3310 3 = true := by decide +kernel
private theorem line19_3313 : batch plan19 3313 3 = true := by decide +kernel

theorem check19_85 : RangeOK plan19 3280 3316 :=
  (stitch (stitch (stitch (ofBatch line19_3280) (stitch (ofBatch line19_3283) (ofBatch line19_3286))) (stitch (ofBatch line19_3289) (stitch (ofBatch line19_3292) (ofBatch line19_3295)))) (stitch (stitch (ofBatch line19_3298) (stitch (ofBatch line19_3301) (ofBatch line19_3304))) (stitch (ofBatch line19_3307) (stitch (ofBatch line19_3310) (ofBatch line19_3313)))))

#print axioms SunPack.check19_85
end SunPack
