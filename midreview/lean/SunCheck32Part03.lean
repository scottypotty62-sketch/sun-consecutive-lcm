import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line32_608 : batch plan32 608 4 = true := by decide +kernel
private theorem line32_612 : batch plan32 612 4 = true := by decide +kernel
private theorem line32_616 : batch plan32 616 4 = true := by decide +kernel
private theorem line32_620 : batch plan32 620 4 = true := by decide +kernel
private theorem line32_624 : batch plan32 624 4 = true := by decide +kernel
private theorem line32_628 : batch plan32 628 4 = true := by decide +kernel
private theorem line32_632 : batch plan32 632 4 = true := by decide +kernel
private theorem line32_636 : batch plan32 636 4 = true := by decide +kernel
private theorem line32_640 : batch plan32 640 4 = true := by decide +kernel
private theorem line32_644 : batch plan32 644 4 = true := by decide +kernel
private theorem line32_648 : batch plan32 648 4 = true := by decide +kernel
private theorem line32_652 : batch plan32 652 4 = true := by decide +kernel

theorem check32_3 : RangeOK plan32 608 656 :=
  (stitch (stitch (stitch (ofBatch line32_608) (stitch (ofBatch line32_612) (ofBatch line32_616))) (stitch (ofBatch line32_620) (stitch (ofBatch line32_624) (ofBatch line32_628)))) (stitch (stitch (ofBatch line32_632) (stitch (ofBatch line32_636) (ofBatch line32_640))) (stitch (ofBatch line32_644) (stitch (ofBatch line32_648) (ofBatch line32_652)))))

#print axioms SunPack.check32_3
end SunPack
