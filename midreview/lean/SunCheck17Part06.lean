import SunMasks17
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line17_496 : batch plan17 496 4 = true := by decide +kernel
private theorem line17_500 : batch plan17 500 4 = true := by decide +kernel
private theorem line17_504 : batch plan17 504 4 = true := by decide +kernel
private theorem line17_508 : batch plan17 508 4 = true := by decide +kernel
private theorem line17_512 : batch plan17 512 4 = true := by decide +kernel
private theorem line17_516 : batch plan17 516 4 = true := by decide +kernel
private theorem line17_520 : batch plan17 520 4 = true := by decide +kernel
private theorem line17_524 : batch plan17 524 4 = true := by decide +kernel
private theorem line17_528 : batch plan17 528 4 = true := by decide +kernel
private theorem line17_532 : batch plan17 532 4 = true := by decide +kernel
private theorem line17_536 : batch plan17 536 4 = true := by decide +kernel
private theorem line17_540 : batch plan17 540 4 = true := by decide +kernel

theorem check17_6 : RangeOK plan17 496 544 :=
  (stitch (stitch (stitch (ofBatch line17_496) (stitch (ofBatch line17_500) (ofBatch line17_504))) (stitch (ofBatch line17_508) (stitch (ofBatch line17_512) (ofBatch line17_516)))) (stitch (stitch (ofBatch line17_520) (stitch (ofBatch line17_524) (ofBatch line17_528))) (stitch (ofBatch line17_532) (stitch (ofBatch line17_536) (ofBatch line17_540)))))

#print axioms SunPack.check17_6
end SunPack
