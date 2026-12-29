import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line32_560 : batch plan32 560 4 = true := by decide +kernel
private theorem line32_564 : batch plan32 564 4 = true := by decide +kernel
private theorem line32_568 : batch plan32 568 4 = true := by decide +kernel
private theorem line32_572 : batch plan32 572 4 = true := by decide +kernel
private theorem line32_576 : batch plan32 576 4 = true := by decide +kernel
private theorem line32_580 : batch plan32 580 4 = true := by decide +kernel
private theorem line32_584 : batch plan32 584 4 = true := by decide +kernel
private theorem line32_588 : batch plan32 588 4 = true := by decide +kernel
private theorem line32_592 : batch plan32 592 4 = true := by decide +kernel
private theorem line32_596 : batch plan32 596 4 = true := by decide +kernel
private theorem line32_600 : batch plan32 600 4 = true := by decide +kernel
private theorem line32_604 : batch plan32 604 4 = true := by decide +kernel

theorem check32_2 : RangeOK plan32 560 608 :=
  (stitch (stitch (stitch (ofBatch line32_560) (stitch (ofBatch line32_564) (ofBatch line32_568))) (stitch (ofBatch line32_572) (stitch (ofBatch line32_576) (ofBatch line32_580)))) (stitch (stitch (ofBatch line32_584) (stitch (ofBatch line32_588) (ofBatch line32_592))) (stitch (ofBatch line32_596) (stitch (ofBatch line32_600) (ofBatch line32_604)))))

#print axioms SunPack.check32_2
end SunPack
