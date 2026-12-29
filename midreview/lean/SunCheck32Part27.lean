import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line32_1760 : batch plan32 1760 4 = true := by decide +kernel
private theorem line32_1764 : batch plan32 1764 4 = true := by decide +kernel
private theorem line32_1768 : batch plan32 1768 4 = true := by decide +kernel
private theorem line32_1772 : batch plan32 1772 4 = true := by decide +kernel
private theorem line32_1776 : batch plan32 1776 4 = true := by decide +kernel
private theorem line32_1780 : batch plan32 1780 4 = true := by decide +kernel
private theorem line32_1784 : batch plan32 1784 4 = true := by decide +kernel
private theorem line32_1788 : batch plan32 1788 4 = true := by decide +kernel
private theorem line32_1792 : batch plan32 1792 4 = true := by decide +kernel
private theorem line32_1796 : batch plan32 1796 4 = true := by decide +kernel
private theorem line32_1800 : batch plan32 1800 4 = true := by decide +kernel
private theorem line32_1804 : batch plan32 1804 4 = true := by decide +kernel

theorem check32_27 : RangeOK plan32 1760 1808 :=
  (stitch (stitch (stitch (ofBatch line32_1760) (stitch (ofBatch line32_1764) (ofBatch line32_1768))) (stitch (ofBatch line32_1772) (stitch (ofBatch line32_1776) (ofBatch line32_1780)))) (stitch (stitch (ofBatch line32_1784) (stitch (ofBatch line32_1788) (ofBatch line32_1792))) (stitch (ofBatch line32_1796) (stitch (ofBatch line32_1800) (ofBatch line32_1804)))))

#print axioms SunPack.check32_27
end SunPack
