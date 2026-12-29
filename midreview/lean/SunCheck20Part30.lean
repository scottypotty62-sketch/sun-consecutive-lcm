import SunMasks20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_1400 : batch plan20 1400 4 = true := by decide +kernel
private theorem line20_1404 : batch plan20 1404 4 = true := by decide +kernel
private theorem line20_1408 : batch plan20 1408 4 = true := by decide +kernel
private theorem line20_1412 : batch plan20 1412 4 = true := by decide +kernel
private theorem line20_1416 : batch plan20 1416 4 = true := by decide +kernel
private theorem line20_1420 : batch plan20 1420 4 = true := by decide +kernel
private theorem line20_1424 : batch plan20 1424 4 = true := by decide +kernel
private theorem line20_1428 : batch plan20 1428 4 = true := by decide +kernel
private theorem line20_1432 : batch plan20 1432 4 = true := by decide +kernel
private theorem line20_1436 : batch plan20 1436 4 = true := by decide +kernel

theorem check20_30 : RangeOK plan20 1400 1440 :=
  (stitch (stitch (stitch (ofBatch line20_1400) (ofBatch line20_1404)) (stitch (ofBatch line20_1408) (stitch (ofBatch line20_1412) (ofBatch line20_1416)))) (stitch (stitch (ofBatch line20_1420) (ofBatch line20_1424)) (stitch (ofBatch line20_1428) (stitch (ofBatch line20_1432) (ofBatch line20_1436)))))

#print axioms SunPack.check20_30
end SunPack
