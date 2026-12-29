import SunMasks20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_360 : batch plan20 360 4 = true := by decide +kernel
private theorem line20_364 : batch plan20 364 4 = true := by decide +kernel
private theorem line20_368 : batch plan20 368 4 = true := by decide +kernel
private theorem line20_372 : batch plan20 372 4 = true := by decide +kernel
private theorem line20_376 : batch plan20 376 4 = true := by decide +kernel
private theorem line20_380 : batch plan20 380 4 = true := by decide +kernel
private theorem line20_384 : batch plan20 384 4 = true := by decide +kernel
private theorem line20_388 : batch plan20 388 4 = true := by decide +kernel
private theorem line20_392 : batch plan20 392 4 = true := by decide +kernel
private theorem line20_396 : batch plan20 396 4 = true := by decide +kernel

theorem check20_4 : RangeOK plan20 360 400 :=
  (stitch (stitch (stitch (ofBatch line20_360) (ofBatch line20_364)) (stitch (ofBatch line20_368) (stitch (ofBatch line20_372) (ofBatch line20_376)))) (stitch (stitch (ofBatch line20_380) (ofBatch line20_384)) (stitch (ofBatch line20_388) (stitch (ofBatch line20_392) (ofBatch line20_396)))))

#print axioms SunPack.check20_4
end SunPack
