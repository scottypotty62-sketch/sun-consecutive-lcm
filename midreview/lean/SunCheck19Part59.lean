import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_2344 : batch plan19 2344 3 = true := by decide +kernel
private theorem line19_2347 : batch plan19 2347 3 = true := by decide +kernel
private theorem line19_2350 : batch plan19 2350 3 = true := by decide +kernel
private theorem line19_2353 : batch plan19 2353 3 = true := by decide +kernel
private theorem line19_2356 : batch plan19 2356 3 = true := by decide +kernel
private theorem line19_2359 : batch plan19 2359 3 = true := by decide +kernel
private theorem line19_2362 : batch plan19 2362 3 = true := by decide +kernel
private theorem line19_2365 : batch plan19 2365 3 = true := by decide +kernel
private theorem line19_2368 : batch plan19 2368 3 = true := by decide +kernel
private theorem line19_2371 : batch plan19 2371 3 = true := by decide +kernel
private theorem line19_2374 : batch plan19 2374 3 = true := by decide +kernel
private theorem line19_2377 : batch plan19 2377 3 = true := by decide +kernel

theorem check19_59 : RangeOK plan19 2344 2380 :=
  (stitch (stitch (stitch (ofBatch line19_2344) (stitch (ofBatch line19_2347) (ofBatch line19_2350))) (stitch (ofBatch line19_2353) (stitch (ofBatch line19_2356) (ofBatch line19_2359)))) (stitch (stitch (ofBatch line19_2362) (stitch (ofBatch line19_2365) (ofBatch line19_2368))) (stitch (ofBatch line19_2371) (stitch (ofBatch line19_2374) (ofBatch line19_2377)))))

#print axioms SunPack.check19_59
end SunPack
