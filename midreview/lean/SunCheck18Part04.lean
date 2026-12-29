import SunMasks18
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line18_400 : batch plan18 400 4 = true := by decide +kernel
private theorem line18_404 : batch plan18 404 4 = true := by decide +kernel
private theorem line18_408 : batch plan18 408 4 = true := by decide +kernel
private theorem line18_412 : batch plan18 412 4 = true := by decide +kernel
private theorem line18_416 : batch plan18 416 4 = true := by decide +kernel
private theorem line18_420 : batch plan18 420 4 = true := by decide +kernel
private theorem line18_424 : batch plan18 424 4 = true := by decide +kernel
private theorem line18_428 : batch plan18 428 4 = true := by decide +kernel
private theorem line18_432 : batch plan18 432 4 = true := by decide +kernel
private theorem line18_436 : batch plan18 436 4 = true := by decide +kernel
private theorem line18_440 : batch plan18 440 4 = true := by decide +kernel
private theorem line18_444 : batch plan18 444 4 = true := by decide +kernel

theorem check18_4 : RangeOK plan18 400 448 :=
  (stitch (stitch (stitch (ofBatch line18_400) (stitch (ofBatch line18_404) (ofBatch line18_408))) (stitch (ofBatch line18_412) (stitch (ofBatch line18_416) (ofBatch line18_420)))) (stitch (stitch (ofBatch line18_424) (stitch (ofBatch line18_428) (ofBatch line18_432))) (stitch (ofBatch line18_436) (stitch (ofBatch line18_440) (ofBatch line18_444)))))

#print axioms SunPack.check18_4
end SunPack
