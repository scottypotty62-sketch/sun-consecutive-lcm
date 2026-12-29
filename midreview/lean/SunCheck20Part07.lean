import SunMasks20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_480 : batch plan20 480 4 = true := by decide +kernel
private theorem line20_484 : batch plan20 484 4 = true := by decide +kernel
private theorem line20_488 : batch plan20 488 4 = true := by decide +kernel
private theorem line20_492 : batch plan20 492 4 = true := by decide +kernel
private theorem line20_496 : batch plan20 496 4 = true := by decide +kernel
private theorem line20_500 : batch plan20 500 4 = true := by decide +kernel
private theorem line20_504 : batch plan20 504 4 = true := by decide +kernel
private theorem line20_508 : batch plan20 508 4 = true := by decide +kernel
private theorem line20_512 : batch plan20 512 4 = true := by decide +kernel
private theorem line20_516 : batch plan20 516 4 = true := by decide +kernel

theorem check20_7 : RangeOK plan20 480 520 :=
  (stitch (stitch (stitch (ofBatch line20_480) (ofBatch line20_484)) (stitch (ofBatch line20_488) (stitch (ofBatch line20_492) (ofBatch line20_496)))) (stitch (stitch (ofBatch line20_500) (ofBatch line20_504)) (stitch (ofBatch line20_508) (stitch (ofBatch line20_512) (ofBatch line20_516)))))

#print axioms SunPack.check20_7
end SunPack
