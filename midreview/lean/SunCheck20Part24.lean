import SunMasks20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_1160 : batch plan20 1160 4 = true := by decide +kernel
private theorem line20_1164 : batch plan20 1164 4 = true := by decide +kernel
private theorem line20_1168 : batch plan20 1168 4 = true := by decide +kernel
private theorem line20_1172 : batch plan20 1172 4 = true := by decide +kernel
private theorem line20_1176 : batch plan20 1176 4 = true := by decide +kernel
private theorem line20_1180 : batch plan20 1180 4 = true := by decide +kernel
private theorem line20_1184 : batch plan20 1184 4 = true := by decide +kernel
private theorem line20_1188 : batch plan20 1188 4 = true := by decide +kernel
private theorem line20_1192 : batch plan20 1192 4 = true := by decide +kernel
private theorem line20_1196 : batch plan20 1196 4 = true := by decide +kernel

theorem check20_24 : RangeOK plan20 1160 1200 :=
  (stitch (stitch (stitch (ofBatch line20_1160) (ofBatch line20_1164)) (stitch (ofBatch line20_1168) (stitch (ofBatch line20_1172) (ofBatch line20_1176)))) (stitch (stitch (ofBatch line20_1180) (ofBatch line20_1184)) (stitch (ofBatch line20_1188) (stitch (ofBatch line20_1192) (ofBatch line20_1196)))))

#print axioms SunPack.check20_24
end SunPack
