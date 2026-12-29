import SunMasks17
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line17_448 : batch plan17 448 4 = true := by decide +kernel
private theorem line17_452 : batch plan17 452 4 = true := by decide +kernel
private theorem line17_456 : batch plan17 456 4 = true := by decide +kernel
private theorem line17_460 : batch plan17 460 4 = true := by decide +kernel
private theorem line17_464 : batch plan17 464 4 = true := by decide +kernel
private theorem line17_468 : batch plan17 468 4 = true := by decide +kernel
private theorem line17_472 : batch plan17 472 4 = true := by decide +kernel
private theorem line17_476 : batch plan17 476 4 = true := by decide +kernel
private theorem line17_480 : batch plan17 480 4 = true := by decide +kernel
private theorem line17_484 : batch plan17 484 4 = true := by decide +kernel
private theorem line17_488 : batch plan17 488 4 = true := by decide +kernel
private theorem line17_492 : batch plan17 492 4 = true := by decide +kernel

theorem check17_5 : RangeOK plan17 448 496 :=
  (stitch (stitch (stitch (ofBatch line17_448) (stitch (ofBatch line17_452) (ofBatch line17_456))) (stitch (ofBatch line17_460) (stitch (ofBatch line17_464) (ofBatch line17_468)))) (stitch (stitch (ofBatch line17_472) (stitch (ofBatch line17_476) (ofBatch line17_480))) (stitch (ofBatch line17_484) (stitch (ofBatch line17_488) (ofBatch line17_492)))))

#print axioms SunPack.check17_5
end SunPack
