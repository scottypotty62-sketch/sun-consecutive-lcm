import SunMasks20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_760 : batch plan20 760 4 = true := by decide +kernel
private theorem line20_764 : batch plan20 764 4 = true := by decide +kernel
private theorem line20_768 : batch plan20 768 4 = true := by decide +kernel
private theorem line20_772 : batch plan20 772 4 = true := by decide +kernel
private theorem line20_776 : batch plan20 776 4 = true := by decide +kernel
private theorem line20_780 : batch plan20 780 4 = true := by decide +kernel
private theorem line20_784 : batch plan20 784 4 = true := by decide +kernel
private theorem line20_788 : batch plan20 788 4 = true := by decide +kernel
private theorem line20_792 : batch plan20 792 4 = true := by decide +kernel
private theorem line20_796 : batch plan20 796 4 = true := by decide +kernel

theorem check20_14 : RangeOK plan20 760 800 :=
  (stitch (stitch (stitch (ofBatch line20_760) (ofBatch line20_764)) (stitch (ofBatch line20_768) (stitch (ofBatch line20_772) (ofBatch line20_776)))) (stitch (stitch (ofBatch line20_780) (ofBatch line20_784)) (stitch (ofBatch line20_788) (stitch (ofBatch line20_792) (ofBatch line20_796)))))

#print axioms SunPack.check20_14
end SunPack
