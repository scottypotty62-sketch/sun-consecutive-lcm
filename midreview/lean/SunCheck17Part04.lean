import SunMasks17
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line17_400 : batch plan17 400 4 = true := by decide +kernel
private theorem line17_404 : batch plan17 404 4 = true := by decide +kernel
private theorem line17_408 : batch plan17 408 4 = true := by decide +kernel
private theorem line17_412 : batch plan17 412 4 = true := by decide +kernel
private theorem line17_416 : batch plan17 416 4 = true := by decide +kernel
private theorem line17_420 : batch plan17 420 4 = true := by decide +kernel
private theorem line17_424 : batch plan17 424 4 = true := by decide +kernel
private theorem line17_428 : batch plan17 428 4 = true := by decide +kernel
private theorem line17_432 : batch plan17 432 4 = true := by decide +kernel
private theorem line17_436 : batch plan17 436 4 = true := by decide +kernel
private theorem line17_440 : batch plan17 440 4 = true := by decide +kernel
private theorem line17_444 : batch plan17 444 4 = true := by decide +kernel

theorem check17_4 : RangeOK plan17 400 448 :=
  (stitch (stitch (stitch (ofBatch line17_400) (stitch (ofBatch line17_404) (ofBatch line17_408))) (stitch (ofBatch line17_412) (stitch (ofBatch line17_416) (ofBatch line17_420)))) (stitch (stitch (ofBatch line17_424) (stitch (ofBatch line17_428) (ofBatch line17_432))) (stitch (ofBatch line17_436) (stitch (ofBatch line17_440) (ofBatch line17_444)))))

#print axioms SunPack.check17_4
end SunPack
