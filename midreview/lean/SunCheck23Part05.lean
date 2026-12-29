import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line23_448 : batch plan23 448 4 = true := by decide +kernel
private theorem line23_452 : batch plan23 452 4 = true := by decide +kernel
private theorem line23_456 : batch plan23 456 4 = true := by decide +kernel
private theorem line23_460 : batch plan23 460 4 = true := by decide +kernel
private theorem line23_464 : batch plan23 464 4 = true := by decide +kernel
private theorem line23_468 : batch plan23 468 4 = true := by decide +kernel
private theorem line23_472 : batch plan23 472 4 = true := by decide +kernel
private theorem line23_476 : batch plan23 476 4 = true := by decide +kernel
private theorem line23_480 : batch plan23 480 4 = true := by decide +kernel
private theorem line23_484 : batch plan23 484 4 = true := by decide +kernel
private theorem line23_488 : batch plan23 488 4 = true := by decide +kernel
private theorem line23_492 : batch plan23 492 4 = true := by decide +kernel

theorem check23_5 : RangeOK plan23 448 496 :=
  (stitch (stitch (stitch (ofBatch line23_448) (stitch (ofBatch line23_452) (ofBatch line23_456))) (stitch (ofBatch line23_460) (stitch (ofBatch line23_464) (ofBatch line23_468)))) (stitch (stitch (ofBatch line23_472) (stitch (ofBatch line23_476) (ofBatch line23_480))) (stitch (ofBatch line23_484) (stitch (ofBatch line23_488) (ofBatch line23_492)))))

#print axioms SunPack.check23_5
end SunPack
