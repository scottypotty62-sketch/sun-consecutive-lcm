import SunThin20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_2320 : batch thin20 2320 4 = true := by decide +kernel
private theorem line20_2324 : batch thin20 2324 4 = true := by decide +kernel
private theorem line20_2328 : batch thin20 2328 4 = true := by decide +kernel
private theorem line20_2332 : batch thin20 2332 4 = true := by decide +kernel
private theorem line20_2336 : batch thin20 2336 4 = true := by decide +kernel
private theorem line20_2340 : batch thin20 2340 4 = true := by decide +kernel
private theorem line20_2344 : batch thin20 2344 4 = true := by decide +kernel
private theorem line20_2348 : batch thin20 2348 4 = true := by decide +kernel
private theorem line20_2352 : batch thin20 2352 4 = true := by decide +kernel
private theorem line20_2356 : batch thin20 2356 4 = true := by decide +kernel

theorem check20_53 : RangeOK thin20 2320 2360 :=
  (stitch (stitch (stitch (ofBatch line20_2320) (ofBatch line20_2324)) (stitch (ofBatch line20_2328) (stitch (ofBatch line20_2332) (ofBatch line20_2336)))) (stitch (stitch (ofBatch line20_2340) (ofBatch line20_2344)) (stitch (ofBatch line20_2348) (stitch (ofBatch line20_2352) (ofBatch line20_2356)))))

#print axioms SunPack.check20_53
end SunPack
