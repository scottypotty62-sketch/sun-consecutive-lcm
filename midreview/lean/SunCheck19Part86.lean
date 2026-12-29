import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_3316 : batch plan19 3316 3 = true := by decide +kernel
private theorem line19_3319 : batch plan19 3319 3 = true := by decide +kernel
private theorem line19_3322 : batch plan19 3322 3 = true := by decide +kernel
private theorem line19_3325 : batch plan19 3325 3 = true := by decide +kernel
private theorem line19_3328 : batch plan19 3328 3 = true := by decide +kernel
private theorem line19_3331 : batch plan19 3331 3 = true := by decide +kernel
private theorem line19_3334 : batch plan19 3334 3 = true := by decide +kernel
private theorem line19_3337 : batch plan19 3337 3 = true := by decide +kernel
private theorem line19_3340 : batch plan19 3340 3 = true := by decide +kernel
private theorem line19_3343 : batch plan19 3343 3 = true := by decide +kernel
private theorem line19_3346 : batch plan19 3346 3 = true := by decide +kernel
private theorem line19_3349 : batch plan19 3349 3 = true := by decide +kernel

theorem check19_86 : RangeOK plan19 3316 3352 :=
  (stitch (stitch (stitch (ofBatch line19_3316) (stitch (ofBatch line19_3319) (ofBatch line19_3322))) (stitch (ofBatch line19_3325) (stitch (ofBatch line19_3328) (ofBatch line19_3331)))) (stitch (stitch (ofBatch line19_3334) (stitch (ofBatch line19_3337) (ofBatch line19_3340))) (stitch (ofBatch line19_3343) (stitch (ofBatch line19_3346) (ofBatch line19_3349)))))

#print axioms SunPack.check19_86
end SunPack
