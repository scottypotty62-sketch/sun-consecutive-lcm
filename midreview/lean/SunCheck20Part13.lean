import SunMasks20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_720 : batch plan20 720 4 = true := by decide +kernel
private theorem line20_724 : batch plan20 724 4 = true := by decide +kernel
private theorem line20_728 : batch plan20 728 4 = true := by decide +kernel
private theorem line20_732 : batch plan20 732 4 = true := by decide +kernel
private theorem line20_736 : batch plan20 736 4 = true := by decide +kernel
private theorem line20_740 : batch plan20 740 4 = true := by decide +kernel
private theorem line20_744 : batch plan20 744 4 = true := by decide +kernel
private theorem line20_748 : batch plan20 748 4 = true := by decide +kernel
private theorem line20_752 : batch plan20 752 4 = true := by decide +kernel
private theorem line20_756 : batch plan20 756 4 = true := by decide +kernel

theorem check20_13 : RangeOK plan20 720 760 :=
  (stitch (stitch (stitch (ofBatch line20_720) (ofBatch line20_724)) (stitch (ofBatch line20_728) (stitch (ofBatch line20_732) (ofBatch line20_736)))) (stitch (stitch (ofBatch line20_740) (ofBatch line20_744)) (stitch (ofBatch line20_748) (stitch (ofBatch line20_752) (ofBatch line20_756)))))

#print axioms SunPack.check20_13
end SunPack
