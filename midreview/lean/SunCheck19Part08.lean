import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_508 : batch plan19 508 3 = true := by decide +kernel
private theorem line19_511 : batch plan19 511 3 = true := by decide +kernel
private theorem line19_514 : batch plan19 514 3 = true := by decide +kernel
private theorem line19_517 : batch plan19 517 3 = true := by decide +kernel
private theorem line19_520 : batch plan19 520 3 = true := by decide +kernel
private theorem line19_523 : batch plan19 523 3 = true := by decide +kernel
private theorem line19_526 : batch plan19 526 3 = true := by decide +kernel
private theorem line19_529 : batch plan19 529 3 = true := by decide +kernel
private theorem line19_532 : batch plan19 532 3 = true := by decide +kernel
private theorem line19_535 : batch plan19 535 3 = true := by decide +kernel
private theorem line19_538 : batch plan19 538 3 = true := by decide +kernel
private theorem line19_541 : batch plan19 541 3 = true := by decide +kernel

theorem check19_8 : RangeOK plan19 508 544 :=
  (stitch (stitch (stitch (ofBatch line19_508) (stitch (ofBatch line19_511) (ofBatch line19_514))) (stitch (ofBatch line19_517) (stitch (ofBatch line19_520) (ofBatch line19_523)))) (stitch (stitch (ofBatch line19_526) (stitch (ofBatch line19_529) (ofBatch line19_532))) (stitch (ofBatch line19_535) (stitch (ofBatch line19_538) (ofBatch line19_541)))))

#print axioms SunPack.check19_8
end SunPack
