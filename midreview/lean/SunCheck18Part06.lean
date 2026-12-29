import SunMasks18
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line18_496 : batch plan18 496 4 = true := by decide +kernel
private theorem line18_500 : batch plan18 500 4 = true := by decide +kernel
private theorem line18_504 : batch plan18 504 4 = true := by decide +kernel
private theorem line18_508 : batch plan18 508 4 = true := by decide +kernel
private theorem line18_512 : batch plan18 512 4 = true := by decide +kernel
private theorem line18_516 : batch plan18 516 4 = true := by decide +kernel
private theorem line18_520 : batch plan18 520 4 = true := by decide +kernel
private theorem line18_524 : batch plan18 524 4 = true := by decide +kernel
private theorem line18_528 : batch plan18 528 4 = true := by decide +kernel
private theorem line18_532 : batch plan18 532 4 = true := by decide +kernel
private theorem line18_536 : batch plan18 536 4 = true := by decide +kernel
private theorem line18_540 : batch plan18 540 4 = true := by decide +kernel

theorem check18_6 : RangeOK plan18 496 544 :=
  (stitch (stitch (stitch (ofBatch line18_496) (stitch (ofBatch line18_500) (ofBatch line18_504))) (stitch (ofBatch line18_508) (stitch (ofBatch line18_512) (ofBatch line18_516)))) (stitch (stitch (ofBatch line18_520) (stitch (ofBatch line18_524) (ofBatch line18_528))) (stitch (ofBatch line18_532) (stitch (ofBatch line18_536) (ofBatch line18_540)))))

#print axioms SunPack.check18_6
end SunPack
