import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line32_1808 : batch plan32 1808 4 = true := by decide +kernel
private theorem line32_1812 : batch plan32 1812 4 = true := by decide +kernel
private theorem line32_1816 : batch plan32 1816 4 = true := by decide +kernel
private theorem line32_1820 : batch plan32 1820 4 = true := by decide +kernel
private theorem line32_1824 : batch plan32 1824 4 = true := by decide +kernel
private theorem line32_1828 : batch plan32 1828 4 = true := by decide +kernel
private theorem line32_1832 : batch plan32 1832 4 = true := by decide +kernel
private theorem line32_1836 : batch plan32 1836 4 = true := by decide +kernel
private theorem line32_1840 : batch plan32 1840 4 = true := by decide +kernel
private theorem line32_1844 : batch plan32 1844 4 = true := by decide +kernel
private theorem line32_1848 : batch plan32 1848 4 = true := by decide +kernel
private theorem line32_1852 : batch plan32 1852 4 = true := by decide +kernel

theorem check32_28 : RangeOK plan32 1808 1856 :=
  (stitch (stitch (stitch (ofBatch line32_1808) (stitch (ofBatch line32_1812) (ofBatch line32_1816))) (stitch (ofBatch line32_1820) (stitch (ofBatch line32_1824) (ofBatch line32_1828)))) (stitch (stitch (ofBatch line32_1832) (stitch (ofBatch line32_1836) (ofBatch line32_1840))) (stitch (ofBatch line32_1844) (stitch (ofBatch line32_1848) (ofBatch line32_1852)))))

#print axioms SunPack.check32_28
end SunPack
