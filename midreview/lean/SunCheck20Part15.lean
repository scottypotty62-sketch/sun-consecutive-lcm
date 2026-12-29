import SunMasks20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_800 : batch plan20 800 4 = true := by decide +kernel
private theorem line20_804 : batch plan20 804 4 = true := by decide +kernel
private theorem line20_808 : batch plan20 808 4 = true := by decide +kernel
private theorem line20_812 : batch plan20 812 4 = true := by decide +kernel
private theorem line20_816 : batch plan20 816 4 = true := by decide +kernel
private theorem line20_820 : batch plan20 820 4 = true := by decide +kernel
private theorem line20_824 : batch plan20 824 4 = true := by decide +kernel
private theorem line20_828 : batch plan20 828 4 = true := by decide +kernel
private theorem line20_832 : batch plan20 832 4 = true := by decide +kernel
private theorem line20_836 : batch plan20 836 4 = true := by decide +kernel

theorem check20_15 : RangeOK plan20 800 840 :=
  (stitch (stitch (stitch (ofBatch line20_800) (ofBatch line20_804)) (stitch (ofBatch line20_808) (stitch (ofBatch line20_812) (ofBatch line20_816)))) (stitch (stitch (ofBatch line20_820) (ofBatch line20_824)) (stitch (ofBatch line20_828) (stitch (ofBatch line20_832) (ofBatch line20_836)))))

#print axioms SunPack.check20_15
end SunPack
