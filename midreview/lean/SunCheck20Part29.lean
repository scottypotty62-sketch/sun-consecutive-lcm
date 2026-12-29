import SunMasks20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_1360 : batch plan20 1360 4 = true := by decide +kernel
private theorem line20_1364 : batch plan20 1364 4 = true := by decide +kernel
private theorem line20_1368 : batch plan20 1368 4 = true := by decide +kernel
private theorem line20_1372 : batch plan20 1372 4 = true := by decide +kernel
private theorem line20_1376 : batch plan20 1376 4 = true := by decide +kernel
private theorem line20_1380 : batch plan20 1380 4 = true := by decide +kernel
private theorem line20_1384 : batch plan20 1384 4 = true := by decide +kernel
private theorem line20_1388 : batch plan20 1388 4 = true := by decide +kernel
private theorem line20_1392 : batch plan20 1392 4 = true := by decide +kernel
private theorem line20_1396 : batch plan20 1396 4 = true := by decide +kernel

theorem check20_29 : RangeOK plan20 1360 1400 :=
  (stitch (stitch (stitch (ofBatch line20_1360) (ofBatch line20_1364)) (stitch (ofBatch line20_1368) (stitch (ofBatch line20_1372) (ofBatch line20_1376)))) (stitch (stitch (ofBatch line20_1380) (ofBatch line20_1384)) (stitch (ofBatch line20_1388) (stitch (ofBatch line20_1392) (ofBatch line20_1396)))))

#print axioms SunPack.check20_29
end SunPack
