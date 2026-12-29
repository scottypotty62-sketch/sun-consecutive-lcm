import SunMasks20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_1240 : batch plan20 1240 4 = true := by decide +kernel
private theorem line20_1244 : batch plan20 1244 4 = true := by decide +kernel
private theorem line20_1248 : batch plan20 1248 4 = true := by decide +kernel
private theorem line20_1252 : batch plan20 1252 4 = true := by decide +kernel
private theorem line20_1256 : batch plan20 1256 4 = true := by decide +kernel
private theorem line20_1260 : batch plan20 1260 4 = true := by decide +kernel
private theorem line20_1264 : batch plan20 1264 4 = true := by decide +kernel
private theorem line20_1268 : batch plan20 1268 4 = true := by decide +kernel
private theorem line20_1272 : batch plan20 1272 4 = true := by decide +kernel
private theorem line20_1276 : batch plan20 1276 4 = true := by decide +kernel

theorem check20_26 : RangeOK plan20 1240 1280 :=
  (stitch (stitch (stitch (ofBatch line20_1240) (ofBatch line20_1244)) (stitch (ofBatch line20_1248) (stitch (ofBatch line20_1252) (ofBatch line20_1256)))) (stitch (stitch (ofBatch line20_1260) (ofBatch line20_1264)) (stitch (ofBatch line20_1268) (stitch (ofBatch line20_1272) (ofBatch line20_1276)))))

#print axioms SunPack.check20_26
end SunPack
