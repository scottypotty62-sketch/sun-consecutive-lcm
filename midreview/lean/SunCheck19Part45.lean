import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_1840 : batch plan19 1840 3 = true := by decide +kernel
private theorem line19_1843 : batch plan19 1843 3 = true := by decide +kernel
private theorem line19_1846 : batch plan19 1846 3 = true := by decide +kernel
private theorem line19_1849 : batch plan19 1849 3 = true := by decide +kernel
private theorem line19_1852 : batch plan19 1852 3 = true := by decide +kernel
private theorem line19_1855 : batch plan19 1855 3 = true := by decide +kernel
private theorem line19_1858 : batch plan19 1858 3 = true := by decide +kernel
private theorem line19_1861 : batch plan19 1861 3 = true := by decide +kernel
private theorem line19_1864 : batch plan19 1864 3 = true := by decide +kernel
private theorem line19_1867 : batch plan19 1867 3 = true := by decide +kernel
private theorem line19_1870 : batch plan19 1870 3 = true := by decide +kernel
private theorem line19_1873 : batch plan19 1873 3 = true := by decide +kernel

theorem check19_45 : RangeOK plan19 1840 1876 :=
  (stitch (stitch (stitch (ofBatch line19_1840) (stitch (ofBatch line19_1843) (ofBatch line19_1846))) (stitch (ofBatch line19_1849) (stitch (ofBatch line19_1852) (ofBatch line19_1855)))) (stitch (stitch (ofBatch line19_1858) (stitch (ofBatch line19_1861) (ofBatch line19_1864))) (stitch (ofBatch line19_1867) (stitch (ofBatch line19_1870) (ofBatch line19_1873)))))

#print axioms SunPack.check19_45
end SunPack
