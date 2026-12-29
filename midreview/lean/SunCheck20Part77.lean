import SunThin20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_3280 : batch thin20 3280 4 = true := by decide +kernel
private theorem line20_3284 : batch thin20 3284 4 = true := by decide +kernel
private theorem line20_3288 : batch thin20 3288 4 = true := by decide +kernel
private theorem line20_3292 : batch thin20 3292 4 = true := by decide +kernel
private theorem line20_3296 : batch thin20 3296 4 = true := by decide +kernel
private theorem line20_3300 : batch thin20 3300 4 = true := by decide +kernel
private theorem line20_3304 : batch thin20 3304 4 = true := by decide +kernel
private theorem line20_3308 : batch thin20 3308 4 = true := by decide +kernel
private theorem line20_3312 : batch thin20 3312 4 = true := by decide +kernel
private theorem line20_3316 : batch thin20 3316 4 = true := by decide +kernel

theorem check20_77 : RangeOK thin20 3280 3320 :=
  (stitch (stitch (stitch (ofBatch line20_3280) (ofBatch line20_3284)) (stitch (ofBatch line20_3288) (stitch (ofBatch line20_3292) (ofBatch line20_3296)))) (stitch (stitch (ofBatch line20_3300) (ofBatch line20_3304)) (stitch (ofBatch line20_3308) (stitch (ofBatch line20_3312) (ofBatch line20_3316)))))

#print axioms SunPack.check20_77
end SunPack
