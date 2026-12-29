import SunThin20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_2400 : batch thin20 2400 4 = true := by decide +kernel
private theorem line20_2404 : batch thin20 2404 4 = true := by decide +kernel
private theorem line20_2408 : batch thin20 2408 4 = true := by decide +kernel
private theorem line20_2412 : batch thin20 2412 4 = true := by decide +kernel
private theorem line20_2416 : batch thin20 2416 4 = true := by decide +kernel
private theorem line20_2420 : batch thin20 2420 4 = true := by decide +kernel
private theorem line20_2424 : batch thin20 2424 4 = true := by decide +kernel
private theorem line20_2428 : batch thin20 2428 4 = true := by decide +kernel
private theorem line20_2432 : batch thin20 2432 4 = true := by decide +kernel
private theorem line20_2436 : batch thin20 2436 4 = true := by decide +kernel

theorem check20_55 : RangeOK thin20 2400 2440 :=
  (stitch (stitch (stitch (ofBatch line20_2400) (ofBatch line20_2404)) (stitch (ofBatch line20_2408) (stitch (ofBatch line20_2412) (ofBatch line20_2416)))) (stitch (stitch (ofBatch line20_2420) (ofBatch line20_2424)) (stitch (ofBatch line20_2428) (stitch (ofBatch line20_2432) (ofBatch line20_2436)))))

#print axioms SunPack.check20_55
end SunPack
