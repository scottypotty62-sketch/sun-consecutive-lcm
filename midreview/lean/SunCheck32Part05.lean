import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line32_704 : batch plan32 704 4 = true := by decide +kernel
private theorem line32_708 : batch plan32 708 4 = true := by decide +kernel
private theorem line32_712 : batch plan32 712 4 = true := by decide +kernel
private theorem line32_716 : batch plan32 716 4 = true := by decide +kernel
private theorem line32_720 : batch plan32 720 4 = true := by decide +kernel
private theorem line32_724 : batch plan32 724 4 = true := by decide +kernel
private theorem line32_728 : batch plan32 728 4 = true := by decide +kernel
private theorem line32_732 : batch plan32 732 4 = true := by decide +kernel
private theorem line32_736 : batch plan32 736 4 = true := by decide +kernel
private theorem line32_740 : batch plan32 740 4 = true := by decide +kernel
private theorem line32_744 : batch plan32 744 4 = true := by decide +kernel
private theorem line32_748 : batch plan32 748 4 = true := by decide +kernel

theorem check32_5 : RangeOK plan32 704 752 :=
  (stitch (stitch (stitch (ofBatch line32_704) (stitch (ofBatch line32_708) (ofBatch line32_712))) (stitch (ofBatch line32_716) (stitch (ofBatch line32_720) (ofBatch line32_724)))) (stitch (stitch (ofBatch line32_728) (stitch (ofBatch line32_732) (ofBatch line32_736))) (stitch (ofBatch line32_740) (stitch (ofBatch line32_744) (ofBatch line32_748)))))

#print axioms SunPack.check32_5
end SunPack
