import SunThin20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_1760 : batch thin20 1760 4 = true := by decide +kernel
private theorem line20_1764 : batch thin20 1764 4 = true := by decide +kernel
private theorem line20_1768 : batch thin20 1768 4 = true := by decide +kernel
private theorem line20_1772 : batch thin20 1772 4 = true := by decide +kernel
private theorem line20_1776 : batch thin20 1776 4 = true := by decide +kernel
private theorem line20_1780 : batch thin20 1780 4 = true := by decide +kernel
private theorem line20_1784 : batch thin20 1784 4 = true := by decide +kernel
private theorem line20_1788 : batch thin20 1788 4 = true := by decide +kernel
private theorem line20_1792 : batch thin20 1792 4 = true := by decide +kernel
private theorem line20_1796 : batch thin20 1796 4 = true := by decide +kernel

theorem check20_39 : RangeOK thin20 1760 1800 :=
  (stitch (stitch (stitch (ofBatch line20_1760) (ofBatch line20_1764)) (stitch (ofBatch line20_1768) (stitch (ofBatch line20_1772) (ofBatch line20_1776)))) (stitch (stitch (ofBatch line20_1780) (ofBatch line20_1784)) (stitch (ofBatch line20_1788) (stitch (ofBatch line20_1792) (ofBatch line20_1796)))))

#print axioms SunPack.check20_39
end SunPack
