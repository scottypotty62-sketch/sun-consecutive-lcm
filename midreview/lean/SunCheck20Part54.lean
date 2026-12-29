import SunThin20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_2360 : batch thin20 2360 4 = true := by decide +kernel
private theorem line20_2364 : batch thin20 2364 4 = true := by decide +kernel
private theorem line20_2368 : batch thin20 2368 4 = true := by decide +kernel
private theorem line20_2372 : batch thin20 2372 4 = true := by decide +kernel
private theorem line20_2376 : batch thin20 2376 4 = true := by decide +kernel
private theorem line20_2380 : batch thin20 2380 4 = true := by decide +kernel
private theorem line20_2384 : batch thin20 2384 4 = true := by decide +kernel
private theorem line20_2388 : batch thin20 2388 4 = true := by decide +kernel
private theorem line20_2392 : batch thin20 2392 4 = true := by decide +kernel
private theorem line20_2396 : batch thin20 2396 4 = true := by decide +kernel

theorem check20_54 : RangeOK thin20 2360 2400 :=
  (stitch (stitch (stitch (ofBatch line20_2360) (ofBatch line20_2364)) (stitch (ofBatch line20_2368) (stitch (ofBatch line20_2372) (ofBatch line20_2376)))) (stitch (stitch (ofBatch line20_2380) (ofBatch line20_2384)) (stitch (ofBatch line20_2388) (stitch (ofBatch line20_2392) (ofBatch line20_2396)))))

#print axioms SunPack.check20_54
end SunPack
