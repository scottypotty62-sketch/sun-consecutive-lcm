import SunMasks20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_680 : batch plan20 680 4 = true := by decide +kernel
private theorem line20_684 : batch plan20 684 4 = true := by decide +kernel
private theorem line20_688 : batch plan20 688 4 = true := by decide +kernel
private theorem line20_692 : batch plan20 692 4 = true := by decide +kernel
private theorem line20_696 : batch plan20 696 4 = true := by decide +kernel
private theorem line20_700 : batch plan20 700 4 = true := by decide +kernel
private theorem line20_704 : batch plan20 704 4 = true := by decide +kernel
private theorem line20_708 : batch plan20 708 4 = true := by decide +kernel
private theorem line20_712 : batch plan20 712 4 = true := by decide +kernel
private theorem line20_716 : batch plan20 716 4 = true := by decide +kernel

theorem check20_12 : RangeOK plan20 680 720 :=
  (stitch (stitch (stitch (ofBatch line20_680) (ofBatch line20_684)) (stitch (ofBatch line20_688) (stitch (ofBatch line20_692) (ofBatch line20_696)))) (stitch (stitch (ofBatch line20_700) (ofBatch line20_704)) (stitch (ofBatch line20_708) (stitch (ofBatch line20_712) (ofBatch line20_716)))))

#print axioms SunPack.check20_12
end SunPack
