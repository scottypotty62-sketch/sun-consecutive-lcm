import SunMasks20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_1280 : batch plan20 1280 4 = true := by decide +kernel
private theorem line20_1284 : batch plan20 1284 4 = true := by decide +kernel
private theorem line20_1288 : batch plan20 1288 4 = true := by decide +kernel
private theorem line20_1292 : batch plan20 1292 4 = true := by decide +kernel
private theorem line20_1296 : batch plan20 1296 4 = true := by decide +kernel
private theorem line20_1300 : batch plan20 1300 4 = true := by decide +kernel
private theorem line20_1304 : batch plan20 1304 4 = true := by decide +kernel
private theorem line20_1308 : batch plan20 1308 4 = true := by decide +kernel
private theorem line20_1312 : batch plan20 1312 4 = true := by decide +kernel
private theorem line20_1316 : batch plan20 1316 4 = true := by decide +kernel

theorem check20_27 : RangeOK plan20 1280 1320 :=
  (stitch (stitch (stitch (ofBatch line20_1280) (ofBatch line20_1284)) (stitch (ofBatch line20_1288) (stitch (ofBatch line20_1292) (ofBatch line20_1296)))) (stitch (stitch (ofBatch line20_1300) (ofBatch line20_1304)) (stitch (ofBatch line20_1308) (stitch (ofBatch line20_1312) (ofBatch line20_1316)))))

#print axioms SunPack.check20_27
end SunPack
