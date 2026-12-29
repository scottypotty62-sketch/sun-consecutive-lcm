import SunMasks20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_600 : batch plan20 600 4 = true := by decide +kernel
private theorem line20_604 : batch plan20 604 4 = true := by decide +kernel
private theorem line20_608 : batch plan20 608 4 = true := by decide +kernel
private theorem line20_612 : batch plan20 612 4 = true := by decide +kernel
private theorem line20_616 : batch plan20 616 4 = true := by decide +kernel
private theorem line20_620 : batch plan20 620 4 = true := by decide +kernel
private theorem line20_624 : batch plan20 624 4 = true := by decide +kernel
private theorem line20_628 : batch plan20 628 4 = true := by decide +kernel
private theorem line20_632 : batch plan20 632 4 = true := by decide +kernel
private theorem line20_636 : batch plan20 636 4 = true := by decide +kernel

theorem check20_10 : RangeOK plan20 600 640 :=
  (stitch (stitch (stitch (ofBatch line20_600) (ofBatch line20_604)) (stitch (ofBatch line20_608) (stitch (ofBatch line20_612) (ofBatch line20_616)))) (stitch (stitch (ofBatch line20_620) (ofBatch line20_624)) (stitch (ofBatch line20_628) (stitch (ofBatch line20_632) (ofBatch line20_636)))))

#print axioms SunPack.check20_10
end SunPack
