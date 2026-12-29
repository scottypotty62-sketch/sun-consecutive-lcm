import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line32_2336 : batch plan32 2336 4 = true := by decide +kernel
private theorem line32_2340 : batch plan32 2340 4 = true := by decide +kernel
private theorem line32_2344 : batch plan32 2344 4 = true := by decide +kernel
private theorem line32_2348 : batch plan32 2348 4 = true := by decide +kernel
private theorem line32_2352 : batch plan32 2352 4 = true := by decide +kernel
private theorem line32_2356 : batch plan32 2356 4 = true := by decide +kernel
private theorem line32_2360 : batch plan32 2360 4 = true := by decide +kernel
private theorem line32_2364 : batch plan32 2364 4 = true := by decide +kernel
private theorem line32_2368 : batch plan32 2368 4 = true := by decide +kernel
private theorem line32_2372 : batch plan32 2372 4 = true := by decide +kernel
private theorem line32_2376 : batch plan32 2376 4 = true := by decide +kernel
private theorem line32_2380 : batch plan32 2380 4 = true := by decide +kernel

theorem check32_39 : RangeOK plan32 2336 2384 :=
  (stitch (stitch (stitch (ofBatch line32_2336) (stitch (ofBatch line32_2340) (ofBatch line32_2344))) (stitch (ofBatch line32_2348) (stitch (ofBatch line32_2352) (ofBatch line32_2356)))) (stitch (stitch (ofBatch line32_2360) (stitch (ofBatch line32_2364) (ofBatch line32_2368))) (stitch (ofBatch line32_2372) (stitch (ofBatch line32_2376) (ofBatch line32_2380)))))

#print axioms SunPack.check32_39
end SunPack
