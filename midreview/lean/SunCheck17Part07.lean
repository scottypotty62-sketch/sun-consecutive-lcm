import SunMasks17
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line17_544 : batch plan17 544 4 = true := by decide +kernel
private theorem line17_548 : batch plan17 548 4 = true := by decide +kernel
private theorem line17_552 : batch plan17 552 4 = true := by decide +kernel
private theorem line17_556 : batch plan17 556 4 = true := by decide +kernel
private theorem line17_560 : batch plan17 560 4 = true := by decide +kernel
private theorem line17_564 : batch plan17 564 4 = true := by decide +kernel
private theorem line17_568 : batch plan17 568 4 = true := by decide +kernel
private theorem line17_572 : batch plan17 572 4 = true := by decide +kernel
private theorem line17_576 : batch plan17 576 4 = true := by decide +kernel
private theorem line17_580 : batch plan17 580 4 = true := by decide +kernel
private theorem line17_584 : batch plan17 584 4 = true := by decide +kernel
private theorem line17_588 : batch plan17 588 4 = true := by decide +kernel

theorem check17_7 : RangeOK plan17 544 592 :=
  (stitch (stitch (stitch (ofBatch line17_544) (stitch (ofBatch line17_548) (ofBatch line17_552))) (stitch (ofBatch line17_556) (stitch (ofBatch line17_560) (ofBatch line17_564)))) (stitch (stitch (ofBatch line17_568) (stitch (ofBatch line17_572) (ofBatch line17_576))) (stitch (ofBatch line17_580) (stitch (ofBatch line17_584) (ofBatch line17_588)))))

#print axioms SunPack.check17_7
end SunPack
