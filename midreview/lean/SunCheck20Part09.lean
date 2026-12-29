import SunMasks20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_560 : batch plan20 560 4 = true := by decide +kernel
private theorem line20_564 : batch plan20 564 4 = true := by decide +kernel
private theorem line20_568 : batch plan20 568 4 = true := by decide +kernel
private theorem line20_572 : batch plan20 572 4 = true := by decide +kernel
private theorem line20_576 : batch plan20 576 4 = true := by decide +kernel
private theorem line20_580 : batch plan20 580 4 = true := by decide +kernel
private theorem line20_584 : batch plan20 584 4 = true := by decide +kernel
private theorem line20_588 : batch plan20 588 4 = true := by decide +kernel
private theorem line20_592 : batch plan20 592 4 = true := by decide +kernel
private theorem line20_596 : batch plan20 596 4 = true := by decide +kernel

theorem check20_9 : RangeOK plan20 560 600 :=
  (stitch (stitch (stitch (ofBatch line20_560) (ofBatch line20_564)) (stitch (ofBatch line20_568) (stitch (ofBatch line20_572) (ofBatch line20_576)))) (stitch (stitch (ofBatch line20_580) (ofBatch line20_584)) (stitch (ofBatch line20_588) (stitch (ofBatch line20_592) (ofBatch line20_596)))))

#print axioms SunPack.check20_9
end SunPack
