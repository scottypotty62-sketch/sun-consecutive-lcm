import SunMasks18
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line18_448 : batch plan18 448 4 = true := by decide +kernel
private theorem line18_452 : batch plan18 452 4 = true := by decide +kernel
private theorem line18_456 : batch plan18 456 4 = true := by decide +kernel
private theorem line18_460 : batch plan18 460 4 = true := by decide +kernel
private theorem line18_464 : batch plan18 464 4 = true := by decide +kernel
private theorem line18_468 : batch plan18 468 4 = true := by decide +kernel
private theorem line18_472 : batch plan18 472 4 = true := by decide +kernel
private theorem line18_476 : batch plan18 476 4 = true := by decide +kernel
private theorem line18_480 : batch plan18 480 4 = true := by decide +kernel
private theorem line18_484 : batch plan18 484 4 = true := by decide +kernel
private theorem line18_488 : batch plan18 488 4 = true := by decide +kernel
private theorem line18_492 : batch plan18 492 4 = true := by decide +kernel

theorem check18_5 : RangeOK plan18 448 496 :=
  (stitch (stitch (stitch (ofBatch line18_448) (stitch (ofBatch line18_452) (ofBatch line18_456))) (stitch (ofBatch line18_460) (stitch (ofBatch line18_464) (ofBatch line18_468)))) (stitch (stitch (ofBatch line18_472) (stitch (ofBatch line18_476) (ofBatch line18_480))) (stitch (ofBatch line18_484) (stitch (ofBatch line18_488) (ofBatch line18_492)))))

#print axioms SunPack.check18_5
end SunPack
