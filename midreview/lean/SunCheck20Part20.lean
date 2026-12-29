import SunMasks20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_1000 : batch plan20 1000 4 = true := by decide +kernel
private theorem line20_1004 : batch plan20 1004 4 = true := by decide +kernel
private theorem line20_1008 : batch plan20 1008 4 = true := by decide +kernel
private theorem line20_1012 : batch plan20 1012 4 = true := by decide +kernel
private theorem line20_1016 : batch plan20 1016 4 = true := by decide +kernel
private theorem line20_1020 : batch plan20 1020 4 = true := by decide +kernel
private theorem line20_1024 : batch plan20 1024 4 = true := by decide +kernel
private theorem line20_1028 : batch plan20 1028 4 = true := by decide +kernel
private theorem line20_1032 : batch plan20 1032 4 = true := by decide +kernel
private theorem line20_1036 : batch plan20 1036 4 = true := by decide +kernel

theorem check20_20 : RangeOK plan20 1000 1040 :=
  (stitch (stitch (stitch (ofBatch line20_1000) (ofBatch line20_1004)) (stitch (ofBatch line20_1008) (stitch (ofBatch line20_1012) (ofBatch line20_1016)))) (stitch (stitch (ofBatch line20_1020) (ofBatch line20_1024)) (stitch (ofBatch line20_1028) (stitch (ofBatch line20_1032) (ofBatch line20_1036)))))

#print axioms SunPack.check20_20
end SunPack
