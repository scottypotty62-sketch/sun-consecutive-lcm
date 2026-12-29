import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line32_2432 : batch plan32 2432 4 = true := by decide +kernel
private theorem line32_2436 : batch plan32 2436 4 = true := by decide +kernel
private theorem line32_2440 : batch plan32 2440 4 = true := by decide +kernel
private theorem line32_2444 : batch plan32 2444 4 = true := by decide +kernel
private theorem line32_2448 : batch plan32 2448 4 = true := by decide +kernel
private theorem line32_2452 : batch plan32 2452 4 = true := by decide +kernel
private theorem line32_2456 : batch plan32 2456 4 = true := by decide +kernel
private theorem line32_2460 : batch plan32 2460 4 = true := by decide +kernel
private theorem line32_2464 : batch plan32 2464 4 = true := by decide +kernel
private theorem line32_2468 : batch plan32 2468 4 = true := by decide +kernel
private theorem line32_2472 : batch plan32 2472 4 = true := by decide +kernel
private theorem line32_2476 : batch plan32 2476 4 = true := by decide +kernel

theorem check32_41 : RangeOK plan32 2432 2480 :=
  (stitch (stitch (stitch (ofBatch line32_2432) (stitch (ofBatch line32_2436) (ofBatch line32_2440))) (stitch (ofBatch line32_2444) (stitch (ofBatch line32_2448) (ofBatch line32_2452)))) (stitch (stitch (ofBatch line32_2456) (stitch (ofBatch line32_2460) (ofBatch line32_2464))) (stitch (ofBatch line32_2468) (stitch (ofBatch line32_2472) (ofBatch line32_2476)))))

#print axioms SunPack.check32_41
end SunPack
