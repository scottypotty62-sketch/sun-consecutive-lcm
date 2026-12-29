import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_2380 : batch plan19 2380 3 = true := by decide +kernel
private theorem line19_2383 : batch plan19 2383 3 = true := by decide +kernel
private theorem line19_2386 : batch plan19 2386 3 = true := by decide +kernel
private theorem line19_2389 : batch plan19 2389 3 = true := by decide +kernel
private theorem line19_2392 : batch plan19 2392 3 = true := by decide +kernel
private theorem line19_2395 : batch plan19 2395 3 = true := by decide +kernel
private theorem line19_2398 : batch plan19 2398 3 = true := by decide +kernel
private theorem line19_2401 : batch plan19 2401 3 = true := by decide +kernel
private theorem line19_2404 : batch plan19 2404 3 = true := by decide +kernel
private theorem line19_2407 : batch plan19 2407 3 = true := by decide +kernel
private theorem line19_2410 : batch plan19 2410 3 = true := by decide +kernel
private theorem line19_2413 : batch plan19 2413 3 = true := by decide +kernel

theorem check19_60 : RangeOK plan19 2380 2416 :=
  (stitch (stitch (stitch (ofBatch line19_2380) (stitch (ofBatch line19_2383) (ofBatch line19_2386))) (stitch (ofBatch line19_2389) (stitch (ofBatch line19_2392) (ofBatch line19_2395)))) (stitch (stitch (ofBatch line19_2398) (stitch (ofBatch line19_2401) (ofBatch line19_2404))) (stitch (ofBatch line19_2407) (stitch (ofBatch line19_2410) (ofBatch line19_2413)))))

#print axioms SunPack.check19_60
end SunPack
