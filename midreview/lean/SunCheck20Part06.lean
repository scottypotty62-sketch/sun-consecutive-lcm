import SunMasks20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_440 : batch plan20 440 4 = true := by decide +kernel
private theorem line20_444 : batch plan20 444 4 = true := by decide +kernel
private theorem line20_448 : batch plan20 448 4 = true := by decide +kernel
private theorem line20_452 : batch plan20 452 4 = true := by decide +kernel
private theorem line20_456 : batch plan20 456 4 = true := by decide +kernel
private theorem line20_460 : batch plan20 460 4 = true := by decide +kernel
private theorem line20_464 : batch plan20 464 4 = true := by decide +kernel
private theorem line20_468 : batch plan20 468 4 = true := by decide +kernel
private theorem line20_472 : batch plan20 472 4 = true := by decide +kernel
private theorem line20_476 : batch plan20 476 4 = true := by decide +kernel

theorem check20_6 : RangeOK plan20 440 480 :=
  (stitch (stitch (stitch (ofBatch line20_440) (ofBatch line20_444)) (stitch (ofBatch line20_448) (stitch (ofBatch line20_452) (ofBatch line20_456)))) (stitch (stitch (ofBatch line20_460) (ofBatch line20_464)) (stitch (ofBatch line20_468) (stitch (ofBatch line20_472) (ofBatch line20_476)))))

#print axioms SunPack.check20_6
end SunPack
