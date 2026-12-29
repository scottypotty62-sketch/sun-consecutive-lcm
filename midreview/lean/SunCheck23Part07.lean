import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line23_544 : batch plan23 544 4 = true := by decide +kernel
private theorem line23_548 : batch plan23 548 4 = true := by decide +kernel
private theorem line23_552 : batch plan23 552 4 = true := by decide +kernel
private theorem line23_556 : batch plan23 556 4 = true := by decide +kernel
private theorem line23_560 : batch plan23 560 4 = true := by decide +kernel
private theorem line23_564 : batch plan23 564 4 = true := by decide +kernel
private theorem line23_568 : batch plan23 568 4 = true := by decide +kernel
private theorem line23_572 : batch plan23 572 4 = true := by decide +kernel
private theorem line23_576 : batch plan23 576 4 = true := by decide +kernel
private theorem line23_580 : batch plan23 580 4 = true := by decide +kernel
private theorem line23_584 : batch plan23 584 4 = true := by decide +kernel
private theorem line23_588 : batch plan23 588 4 = true := by decide +kernel

theorem check23_7 : RangeOK plan23 544 592 :=
  (stitch (stitch (stitch (ofBatch line23_544) (stitch (ofBatch line23_548) (ofBatch line23_552))) (stitch (ofBatch line23_556) (stitch (ofBatch line23_560) (ofBatch line23_564)))) (stitch (stitch (ofBatch line23_568) (stitch (ofBatch line23_572) (ofBatch line23_576))) (stitch (ofBatch line23_580) (stitch (ofBatch line23_584) (ofBatch line23_588)))))

#print axioms SunPack.check23_7
end SunPack
