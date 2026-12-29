import SunMasks17weak
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line17weak_544 : batch plan17weak 544 4 = true := by decide +kernel
private theorem line17weak_548 : batch plan17weak 548 4 = true := by decide +kernel
private theorem line17weak_552 : batch plan17weak 552 4 = true := by decide +kernel
private theorem line17weak_556 : batch plan17weak 556 4 = true := by decide +kernel
private theorem line17weak_560 : batch plan17weak 560 4 = true := by decide +kernel
private theorem line17weak_564 : batch plan17weak 564 4 = true := by decide +kernel
private theorem line17weak_568 : batch plan17weak 568 4 = true := by decide +kernel
private theorem line17weak_572 : batch plan17weak 572 4 = true := by decide +kernel
private theorem line17weak_576 : batch plan17weak 576 4 = true := by decide +kernel
private theorem line17weak_580 : batch plan17weak 580 4 = true := by decide +kernel
private theorem line17weak_584 : batch plan17weak 584 4 = true := by decide +kernel
private theorem line17weak_588 : batch plan17weak 588 4 = true := by decide +kernel

theorem check17weak_7 : RangeOK plan17weak 544 592 :=
  (stitch (stitch (stitch (ofBatch line17weak_544) (stitch (ofBatch line17weak_548) (ofBatch line17weak_552))) (stitch (ofBatch line17weak_556) (stitch (ofBatch line17weak_560) (ofBatch line17weak_564)))) (stitch (stitch (ofBatch line17weak_568) (stitch (ofBatch line17weak_572) (ofBatch line17weak_576))) (stitch (ofBatch line17weak_580) (stitch (ofBatch line17weak_584) (ofBatch line17weak_588)))))

#print axioms SunPack.check17weak_7
end SunPack
