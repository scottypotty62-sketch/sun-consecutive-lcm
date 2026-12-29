import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line23_1744 : batch plan23 1744 4 = true := by decide +kernel
private theorem line23_1748 : batch plan23 1748 4 = true := by decide +kernel
private theorem line23_1752 : batch plan23 1752 4 = true := by decide +kernel
private theorem line23_1756 : batch plan23 1756 4 = true := by decide +kernel
private theorem line23_1760 : batch plan23 1760 4 = true := by decide +kernel
private theorem line23_1764 : batch plan23 1764 4 = true := by decide +kernel
private theorem line23_1768 : batch plan23 1768 4 = true := by decide +kernel
private theorem line23_1772 : batch plan23 1772 4 = true := by decide +kernel
private theorem line23_1776 : batch plan23 1776 4 = true := by decide +kernel
private theorem line23_1780 : batch plan23 1780 4 = true := by decide +kernel
private theorem line23_1784 : batch plan23 1784 4 = true := by decide +kernel
private theorem line23_1788 : batch plan23 1788 2 = true := by decide +kernel

theorem check23_32 : RangeOK plan23 1744 1790 :=
  (stitch (stitch (stitch (ofBatch line23_1744) (stitch (ofBatch line23_1748) (ofBatch line23_1752))) (stitch (ofBatch line23_1756) (stitch (ofBatch line23_1760) (ofBatch line23_1764)))) (stitch (stitch (ofBatch line23_1768) (stitch (ofBatch line23_1772) (ofBatch line23_1776))) (stitch (ofBatch line23_1780) (stitch (ofBatch line23_1784) (ofBatch line23_1788)))))

#print axioms SunPack.check23_32
end SunPack
