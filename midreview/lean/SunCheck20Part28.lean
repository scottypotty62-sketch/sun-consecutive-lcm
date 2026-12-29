import SunMasks20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_1320 : batch plan20 1320 4 = true := by decide +kernel
private theorem line20_1324 : batch plan20 1324 4 = true := by decide +kernel
private theorem line20_1328 : batch plan20 1328 4 = true := by decide +kernel
private theorem line20_1332 : batch plan20 1332 4 = true := by decide +kernel
private theorem line20_1336 : batch plan20 1336 4 = true := by decide +kernel
private theorem line20_1340 : batch plan20 1340 4 = true := by decide +kernel
private theorem line20_1344 : batch plan20 1344 4 = true := by decide +kernel
private theorem line20_1348 : batch plan20 1348 4 = true := by decide +kernel
private theorem line20_1352 : batch plan20 1352 4 = true := by decide +kernel
private theorem line20_1356 : batch plan20 1356 4 = true := by decide +kernel

theorem check20_28 : RangeOK plan20 1320 1360 :=
  (stitch (stitch (stitch (ofBatch line20_1320) (ofBatch line20_1324)) (stitch (ofBatch line20_1328) (stitch (ofBatch line20_1332) (ofBatch line20_1336)))) (stitch (stitch (ofBatch line20_1340) (ofBatch line20_1344)) (stitch (ofBatch line20_1348) (stitch (ofBatch line20_1352) (ofBatch line20_1356)))))

#print axioms SunPack.check20_28
end SunPack
