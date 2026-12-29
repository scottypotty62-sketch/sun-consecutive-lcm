import SunMasks18
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line18_1744 : batch plan18 1744 4 = true := by decide +kernel
private theorem line18_1748 : batch plan18 1748 4 = true := by decide +kernel
private theorem line18_1752 : batch plan18 1752 4 = true := by decide +kernel
private theorem line18_1756 : batch plan18 1756 4 = true := by decide +kernel
private theorem line18_1760 : batch plan18 1760 4 = true := by decide +kernel
private theorem line18_1764 : batch plan18 1764 4 = true := by decide +kernel
private theorem line18_1768 : batch plan18 1768 4 = true := by decide +kernel
private theorem line18_1772 : batch plan18 1772 4 = true := by decide +kernel
private theorem line18_1776 : batch plan18 1776 4 = true := by decide +kernel
private theorem line18_1780 : batch plan18 1780 4 = true := by decide +kernel
private theorem line18_1784 : batch plan18 1784 4 = true := by decide +kernel
private theorem line18_1788 : batch plan18 1788 2 = true := by decide +kernel

theorem check18_32 : RangeOK plan18 1744 1790 :=
  (stitch (stitch (stitch (ofBatch line18_1744) (stitch (ofBatch line18_1748) (ofBatch line18_1752))) (stitch (ofBatch line18_1756) (stitch (ofBatch line18_1760) (ofBatch line18_1764)))) (stitch (stitch (ofBatch line18_1768) (stitch (ofBatch line18_1772) (ofBatch line18_1776))) (stitch (ofBatch line18_1780) (stitch (ofBatch line18_1784) (ofBatch line18_1788)))))

#print axioms SunPack.check18_32
end SunPack
