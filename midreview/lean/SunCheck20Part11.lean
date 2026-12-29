import SunMasks20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_640 : batch plan20 640 4 = true := by decide +kernel
private theorem line20_644 : batch plan20 644 4 = true := by decide +kernel
private theorem line20_648 : batch plan20 648 4 = true := by decide +kernel
private theorem line20_652 : batch plan20 652 4 = true := by decide +kernel
private theorem line20_656 : batch plan20 656 4 = true := by decide +kernel
private theorem line20_660 : batch plan20 660 4 = true := by decide +kernel
private theorem line20_664 : batch plan20 664 4 = true := by decide +kernel
private theorem line20_668 : batch plan20 668 4 = true := by decide +kernel
private theorem line20_672 : batch plan20 672 4 = true := by decide +kernel
private theorem line20_676 : batch plan20 676 4 = true := by decide +kernel

theorem check20_11 : RangeOK plan20 640 680 :=
  (stitch (stitch (stitch (ofBatch line20_640) (ofBatch line20_644)) (stitch (ofBatch line20_648) (stitch (ofBatch line20_652) (ofBatch line20_656)))) (stitch (stitch (ofBatch line20_660) (ofBatch line20_664)) (stitch (ofBatch line20_668) (stitch (ofBatch line20_672) (ofBatch line20_676)))))

#print axioms SunPack.check20_11
end SunPack
