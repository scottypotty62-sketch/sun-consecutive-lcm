import SunMasks20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_400 : batch plan20 400 4 = true := by decide +kernel
private theorem line20_404 : batch plan20 404 4 = true := by decide +kernel
private theorem line20_408 : batch plan20 408 4 = true := by decide +kernel
private theorem line20_412 : batch plan20 412 4 = true := by decide +kernel
private theorem line20_416 : batch plan20 416 4 = true := by decide +kernel
private theorem line20_420 : batch plan20 420 4 = true := by decide +kernel
private theorem line20_424 : batch plan20 424 4 = true := by decide +kernel
private theorem line20_428 : batch plan20 428 4 = true := by decide +kernel
private theorem line20_432 : batch plan20 432 4 = true := by decide +kernel
private theorem line20_436 : batch plan20 436 4 = true := by decide +kernel

theorem check20_5 : RangeOK plan20 400 440 :=
  (stitch (stitch (stitch (ofBatch line20_400) (ofBatch line20_404)) (stitch (ofBatch line20_408) (stitch (ofBatch line20_412) (ofBatch line20_416)))) (stitch (stitch (ofBatch line20_420) (ofBatch line20_424)) (stitch (ofBatch line20_428) (stitch (ofBatch line20_432) (ofBatch line20_436)))))

#print axioms SunPack.check20_5
end SunPack
