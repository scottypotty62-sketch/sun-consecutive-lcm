import SunMasks17weak
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line17weak_448 : batch plan17weak 448 4 = true := by decide +kernel
private theorem line17weak_452 : batch plan17weak 452 4 = true := by decide +kernel
private theorem line17weak_456 : batch plan17weak 456 4 = true := by decide +kernel
private theorem line17weak_460 : batch plan17weak 460 4 = true := by decide +kernel
private theorem line17weak_464 : batch plan17weak 464 4 = true := by decide +kernel
private theorem line17weak_468 : batch plan17weak 468 4 = true := by decide +kernel
private theorem line17weak_472 : batch plan17weak 472 4 = true := by decide +kernel
private theorem line17weak_476 : batch plan17weak 476 4 = true := by decide +kernel
private theorem line17weak_480 : batch plan17weak 480 4 = true := by decide +kernel
private theorem line17weak_484 : batch plan17weak 484 4 = true := by decide +kernel
private theorem line17weak_488 : batch plan17weak 488 4 = true := by decide +kernel
private theorem line17weak_492 : batch plan17weak 492 4 = true := by decide +kernel

theorem check17weak_5 : RangeOK plan17weak 448 496 :=
  (stitch (stitch (stitch (ofBatch line17weak_448) (stitch (ofBatch line17weak_452) (ofBatch line17weak_456))) (stitch (ofBatch line17weak_460) (stitch (ofBatch line17weak_464) (ofBatch line17weak_468)))) (stitch (stitch (ofBatch line17weak_472) (stitch (ofBatch line17weak_476) (ofBatch line17weak_480))) (stitch (ofBatch line17weak_484) (stitch (ofBatch line17weak_488) (ofBatch line17weak_492)))))

#print axioms SunPack.check17weak_5
end SunPack
