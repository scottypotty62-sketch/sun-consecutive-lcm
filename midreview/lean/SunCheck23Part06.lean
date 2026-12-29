import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line23_496 : batch plan23 496 4 = true := by decide +kernel
private theorem line23_500 : batch plan23 500 4 = true := by decide +kernel
private theorem line23_504 : batch plan23 504 4 = true := by decide +kernel
private theorem line23_508 : batch plan23 508 4 = true := by decide +kernel
private theorem line23_512 : batch plan23 512 4 = true := by decide +kernel
private theorem line23_516 : batch plan23 516 4 = true := by decide +kernel
private theorem line23_520 : batch plan23 520 4 = true := by decide +kernel
private theorem line23_524 : batch plan23 524 4 = true := by decide +kernel
private theorem line23_528 : batch plan23 528 4 = true := by decide +kernel
private theorem line23_532 : batch plan23 532 4 = true := by decide +kernel
private theorem line23_536 : batch plan23 536 4 = true := by decide +kernel
private theorem line23_540 : batch plan23 540 4 = true := by decide +kernel

theorem check23_6 : RangeOK plan23 496 544 :=
  (stitch (stitch (stitch (ofBatch line23_496) (stitch (ofBatch line23_500) (ofBatch line23_504))) (stitch (ofBatch line23_508) (stitch (ofBatch line23_512) (ofBatch line23_516)))) (stitch (stitch (ofBatch line23_520) (stitch (ofBatch line23_524) (ofBatch line23_528))) (stitch (ofBatch line23_532) (stitch (ofBatch line23_536) (ofBatch line23_540)))))

#print axioms SunPack.check23_6
end SunPack
