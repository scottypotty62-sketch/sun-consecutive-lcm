import SunMasks20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_1120 : batch plan20 1120 4 = true := by decide +kernel
private theorem line20_1124 : batch plan20 1124 4 = true := by decide +kernel
private theorem line20_1128 : batch plan20 1128 4 = true := by decide +kernel
private theorem line20_1132 : batch plan20 1132 4 = true := by decide +kernel
private theorem line20_1136 : batch plan20 1136 4 = true := by decide +kernel
private theorem line20_1140 : batch plan20 1140 4 = true := by decide +kernel
private theorem line20_1144 : batch plan20 1144 4 = true := by decide +kernel
private theorem line20_1148 : batch plan20 1148 4 = true := by decide +kernel
private theorem line20_1152 : batch plan20 1152 4 = true := by decide +kernel
private theorem line20_1156 : batch plan20 1156 4 = true := by decide +kernel

theorem check20_23 : RangeOK plan20 1120 1160 :=
  (stitch (stitch (stitch (ofBatch line20_1120) (ofBatch line20_1124)) (stitch (ofBatch line20_1128) (stitch (ofBatch line20_1132) (ofBatch line20_1136)))) (stitch (stitch (ofBatch line20_1140) (ofBatch line20_1144)) (stitch (ofBatch line20_1148) (stitch (ofBatch line20_1152) (ofBatch line20_1156)))))

#print axioms SunPack.check20_23
end SunPack
