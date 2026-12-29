import SunMasks20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_880 : batch plan20 880 4 = true := by decide +kernel
private theorem line20_884 : batch plan20 884 4 = true := by decide +kernel
private theorem line20_888 : batch plan20 888 4 = true := by decide +kernel
private theorem line20_892 : batch plan20 892 4 = true := by decide +kernel
private theorem line20_896 : batch plan20 896 4 = true := by decide +kernel
private theorem line20_900 : batch plan20 900 4 = true := by decide +kernel
private theorem line20_904 : batch plan20 904 4 = true := by decide +kernel
private theorem line20_908 : batch plan20 908 4 = true := by decide +kernel
private theorem line20_912 : batch plan20 912 4 = true := by decide +kernel
private theorem line20_916 : batch plan20 916 4 = true := by decide +kernel

theorem check20_17 : RangeOK plan20 880 920 :=
  (stitch (stitch (stitch (ofBatch line20_880) (ofBatch line20_884)) (stitch (ofBatch line20_888) (stitch (ofBatch line20_892) (ofBatch line20_896)))) (stitch (stitch (ofBatch line20_900) (ofBatch line20_904)) (stitch (ofBatch line20_908) (stitch (ofBatch line20_912) (ofBatch line20_916)))))

#print axioms SunPack.check20_17
end SunPack
