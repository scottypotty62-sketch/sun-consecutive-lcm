import SunMasks17weak
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line17weak_496 : batch plan17weak 496 4 = true := by decide +kernel
private theorem line17weak_500 : batch plan17weak 500 4 = true := by decide +kernel
private theorem line17weak_504 : batch plan17weak 504 4 = true := by decide +kernel
private theorem line17weak_508 : batch plan17weak 508 4 = true := by decide +kernel
private theorem line17weak_512 : batch plan17weak 512 4 = true := by decide +kernel
private theorem line17weak_516 : batch plan17weak 516 4 = true := by decide +kernel
private theorem line17weak_520 : batch plan17weak 520 4 = true := by decide +kernel
private theorem line17weak_524 : batch plan17weak 524 4 = true := by decide +kernel
private theorem line17weak_528 : batch plan17weak 528 4 = true := by decide +kernel
private theorem line17weak_532 : batch plan17weak 532 4 = true := by decide +kernel
private theorem line17weak_536 : batch plan17weak 536 4 = true := by decide +kernel
private theorem line17weak_540 : batch plan17weak 540 4 = true := by decide +kernel

theorem check17weak_6 : RangeOK plan17weak 496 544 :=
  (stitch (stitch (stitch (ofBatch line17weak_496) (stitch (ofBatch line17weak_500) (ofBatch line17weak_504))) (stitch (ofBatch line17weak_508) (stitch (ofBatch line17weak_512) (ofBatch line17weak_516)))) (stitch (stitch (ofBatch line17weak_520) (stitch (ofBatch line17weak_524) (ofBatch line17weak_528))) (stitch (ofBatch line17weak_532) (stitch (ofBatch line17weak_536) (ofBatch line17weak_540)))))

#print axioms SunPack.check17weak_6
end SunPack
