import SunMasks20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_520 : batch plan20 520 4 = true := by decide +kernel
private theorem line20_524 : batch plan20 524 4 = true := by decide +kernel
private theorem line20_528 : batch plan20 528 4 = true := by decide +kernel
private theorem line20_532 : batch plan20 532 4 = true := by decide +kernel
private theorem line20_536 : batch plan20 536 4 = true := by decide +kernel
private theorem line20_540 : batch plan20 540 4 = true := by decide +kernel
private theorem line20_544 : batch plan20 544 4 = true := by decide +kernel
private theorem line20_548 : batch plan20 548 4 = true := by decide +kernel
private theorem line20_552 : batch plan20 552 4 = true := by decide +kernel
private theorem line20_556 : batch plan20 556 4 = true := by decide +kernel

theorem check20_8 : RangeOK plan20 520 560 :=
  (stitch (stitch (stitch (ofBatch line20_520) (ofBatch line20_524)) (stitch (ofBatch line20_528) (stitch (ofBatch line20_532) (ofBatch line20_536)))) (stitch (stitch (ofBatch line20_540) (ofBatch line20_544)) (stitch (ofBatch line20_548) (stitch (ofBatch line20_552) (ofBatch line20_556)))))

#print axioms SunPack.check20_8
end SunPack
