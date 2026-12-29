import SunMasks20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_1080 : batch plan20 1080 4 = true := by decide +kernel
private theorem line20_1084 : batch plan20 1084 4 = true := by decide +kernel
private theorem line20_1088 : batch plan20 1088 4 = true := by decide +kernel
private theorem line20_1092 : batch plan20 1092 4 = true := by decide +kernel
private theorem line20_1096 : batch plan20 1096 4 = true := by decide +kernel
private theorem line20_1100 : batch plan20 1100 4 = true := by decide +kernel
private theorem line20_1104 : batch plan20 1104 4 = true := by decide +kernel
private theorem line20_1108 : batch plan20 1108 4 = true := by decide +kernel
private theorem line20_1112 : batch plan20 1112 4 = true := by decide +kernel
private theorem line20_1116 : batch plan20 1116 4 = true := by decide +kernel

theorem check20_22 : RangeOK plan20 1080 1120 :=
  (stitch (stitch (stitch (ofBatch line20_1080) (ofBatch line20_1084)) (stitch (ofBatch line20_1088) (stitch (ofBatch line20_1092) (ofBatch line20_1096)))) (stitch (stitch (ofBatch line20_1100) (ofBatch line20_1104)) (stitch (ofBatch line20_1108) (stitch (ofBatch line20_1112) (ofBatch line20_1116)))))

#print axioms SunPack.check20_22
end SunPack
