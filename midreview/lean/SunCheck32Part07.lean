import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line32_800 : batch plan32 800 4 = true := by decide +kernel
private theorem line32_804 : batch plan32 804 4 = true := by decide +kernel
private theorem line32_808 : batch plan32 808 4 = true := by decide +kernel
private theorem line32_812 : batch plan32 812 4 = true := by decide +kernel
private theorem line32_816 : batch plan32 816 4 = true := by decide +kernel
private theorem line32_820 : batch plan32 820 4 = true := by decide +kernel
private theorem line32_824 : batch plan32 824 4 = true := by decide +kernel
private theorem line32_828 : batch plan32 828 4 = true := by decide +kernel
private theorem line32_832 : batch plan32 832 4 = true := by decide +kernel
private theorem line32_836 : batch plan32 836 4 = true := by decide +kernel
private theorem line32_840 : batch plan32 840 4 = true := by decide +kernel
private theorem line32_844 : batch plan32 844 4 = true := by decide +kernel

theorem check32_7 : RangeOK plan32 800 848 :=
  (stitch (stitch (stitch (ofBatch line32_800) (stitch (ofBatch line32_804) (ofBatch line32_808))) (stitch (ofBatch line32_812) (stitch (ofBatch line32_816) (ofBatch line32_820)))) (stitch (stitch (ofBatch line32_824) (stitch (ofBatch line32_828) (ofBatch line32_832))) (stitch (ofBatch line32_836) (stitch (ofBatch line32_840) (ofBatch line32_844)))))

#print axioms SunPack.check32_7
end SunPack
