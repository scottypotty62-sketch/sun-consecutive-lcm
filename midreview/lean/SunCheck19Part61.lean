import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_2416 : batch plan19 2416 3 = true := by decide +kernel
private theorem line19_2419 : batch plan19 2419 3 = true := by decide +kernel
private theorem line19_2422 : batch plan19 2422 3 = true := by decide +kernel
private theorem line19_2425 : batch plan19 2425 3 = true := by decide +kernel
private theorem line19_2428 : batch plan19 2428 3 = true := by decide +kernel
private theorem line19_2431 : batch plan19 2431 3 = true := by decide +kernel
private theorem line19_2434 : batch plan19 2434 3 = true := by decide +kernel
private theorem line19_2437 : batch plan19 2437 3 = true := by decide +kernel
private theorem line19_2440 : batch plan19 2440 3 = true := by decide +kernel
private theorem line19_2443 : batch plan19 2443 3 = true := by decide +kernel
private theorem line19_2446 : batch plan19 2446 3 = true := by decide +kernel
private theorem line19_2449 : batch plan19 2449 3 = true := by decide +kernel

theorem check19_61 : RangeOK plan19 2416 2452 :=
  (stitch (stitch (stitch (ofBatch line19_2416) (stitch (ofBatch line19_2419) (ofBatch line19_2422))) (stitch (ofBatch line19_2425) (stitch (ofBatch line19_2428) (ofBatch line19_2431)))) (stitch (stitch (ofBatch line19_2434) (stitch (ofBatch line19_2437) (ofBatch line19_2440))) (stitch (ofBatch line19_2443) (stitch (ofBatch line19_2446) (ofBatch line19_2449)))))

#print axioms SunPack.check19_61
end SunPack
