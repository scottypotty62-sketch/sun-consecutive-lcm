import SunMasks20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_320 : batch plan20 320 4 = true := by decide +kernel
private theorem line20_324 : batch plan20 324 4 = true := by decide +kernel
private theorem line20_328 : batch plan20 328 4 = true := by decide +kernel
private theorem line20_332 : batch plan20 332 4 = true := by decide +kernel
private theorem line20_336 : batch plan20 336 4 = true := by decide +kernel
private theorem line20_340 : batch plan20 340 4 = true := by decide +kernel
private theorem line20_344 : batch plan20 344 4 = true := by decide +kernel
private theorem line20_348 : batch plan20 348 4 = true := by decide +kernel
private theorem line20_352 : batch plan20 352 4 = true := by decide +kernel
private theorem line20_356 : batch plan20 356 4 = true := by decide +kernel

theorem check20_3 : RangeOK plan20 320 360 :=
  (stitch (stitch (stitch (ofBatch line20_320) (ofBatch line20_324)) (stitch (ofBatch line20_328) (stitch (ofBatch line20_332) (ofBatch line20_336)))) (stitch (stitch (ofBatch line20_340) (ofBatch line20_344)) (stitch (ofBatch line20_348) (stitch (ofBatch line20_352) (ofBatch line20_356)))))

#print axioms SunPack.check20_3
end SunPack
