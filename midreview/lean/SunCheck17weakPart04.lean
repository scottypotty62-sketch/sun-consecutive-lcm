import SunMasks17weak
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line17weak_400 : batch plan17weak 400 4 = true := by decide +kernel
private theorem line17weak_404 : batch plan17weak 404 4 = true := by decide +kernel
private theorem line17weak_408 : batch plan17weak 408 4 = true := by decide +kernel
private theorem line17weak_412 : batch plan17weak 412 4 = true := by decide +kernel
private theorem line17weak_416 : batch plan17weak 416 4 = true := by decide +kernel
private theorem line17weak_420 : batch plan17weak 420 4 = true := by decide +kernel
private theorem line17weak_424 : batch plan17weak 424 4 = true := by decide +kernel
private theorem line17weak_428 : batch plan17weak 428 4 = true := by decide +kernel
private theorem line17weak_432 : batch plan17weak 432 4 = true := by decide +kernel
private theorem line17weak_436 : batch plan17weak 436 4 = true := by decide +kernel
private theorem line17weak_440 : batch plan17weak 440 4 = true := by decide +kernel
private theorem line17weak_444 : batch plan17weak 444 4 = true := by decide +kernel

theorem check17weak_4 : RangeOK plan17weak 400 448 :=
  (stitch (stitch (stitch (ofBatch line17weak_400) (stitch (ofBatch line17weak_404) (ofBatch line17weak_408))) (stitch (ofBatch line17weak_412) (stitch (ofBatch line17weak_416) (ofBatch line17weak_420)))) (stitch (stitch (ofBatch line17weak_424) (stitch (ofBatch line17weak_428) (ofBatch line17weak_432))) (stitch (ofBatch line17weak_436) (stitch (ofBatch line17weak_440) (ofBatch line17weak_444)))))

#print axioms SunPack.check17weak_4
end SunPack
