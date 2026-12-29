import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line23_400 : batch plan23 400 4 = true := by decide +kernel
private theorem line23_404 : batch plan23 404 4 = true := by decide +kernel
private theorem line23_408 : batch plan23 408 4 = true := by decide +kernel
private theorem line23_412 : batch plan23 412 4 = true := by decide +kernel
private theorem line23_416 : batch plan23 416 4 = true := by decide +kernel
private theorem line23_420 : batch plan23 420 4 = true := by decide +kernel
private theorem line23_424 : batch plan23 424 4 = true := by decide +kernel
private theorem line23_428 : batch plan23 428 4 = true := by decide +kernel
private theorem line23_432 : batch plan23 432 4 = true := by decide +kernel
private theorem line23_436 : batch plan23 436 4 = true := by decide +kernel
private theorem line23_440 : batch plan23 440 4 = true := by decide +kernel
private theorem line23_444 : batch plan23 444 4 = true := by decide +kernel

theorem check23_4 : RangeOK plan23 400 448 :=
  (stitch (stitch (stitch (ofBatch line23_400) (stitch (ofBatch line23_404) (ofBatch line23_408))) (stitch (ofBatch line23_412) (stitch (ofBatch line23_416) (ofBatch line23_420)))) (stitch (stitch (ofBatch line23_424) (stitch (ofBatch line23_428) (ofBatch line23_432))) (stitch (ofBatch line23_436) (stitch (ofBatch line23_440) (ofBatch line23_444)))))

#print axioms SunPack.check23_4
end SunPack
