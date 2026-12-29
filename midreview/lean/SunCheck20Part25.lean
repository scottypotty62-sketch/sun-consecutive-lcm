import SunMasks20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_1200 : batch plan20 1200 4 = true := by decide +kernel
private theorem line20_1204 : batch plan20 1204 4 = true := by decide +kernel
private theorem line20_1208 : batch plan20 1208 4 = true := by decide +kernel
private theorem line20_1212 : batch plan20 1212 4 = true := by decide +kernel
private theorem line20_1216 : batch plan20 1216 4 = true := by decide +kernel
private theorem line20_1220 : batch plan20 1220 4 = true := by decide +kernel
private theorem line20_1224 : batch plan20 1224 4 = true := by decide +kernel
private theorem line20_1228 : batch plan20 1228 4 = true := by decide +kernel
private theorem line20_1232 : batch plan20 1232 4 = true := by decide +kernel
private theorem line20_1236 : batch plan20 1236 4 = true := by decide +kernel

theorem check20_25 : RangeOK plan20 1200 1240 :=
  (stitch (stitch (stitch (ofBatch line20_1200) (ofBatch line20_1204)) (stitch (ofBatch line20_1208) (stitch (ofBatch line20_1212) (ofBatch line20_1216)))) (stitch (stitch (ofBatch line20_1220) (ofBatch line20_1224)) (stitch (ofBatch line20_1228) (stitch (ofBatch line20_1232) (ofBatch line20_1236)))))

#print axioms SunPack.check20_25
end SunPack
