import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line32_1856 : batch plan32 1856 4 = true := by decide +kernel
private theorem line32_1860 : batch plan32 1860 4 = true := by decide +kernel
private theorem line32_1864 : batch plan32 1864 4 = true := by decide +kernel
private theorem line32_1868 : batch plan32 1868 4 = true := by decide +kernel
private theorem line32_1872 : batch plan32 1872 4 = true := by decide +kernel
private theorem line32_1876 : batch plan32 1876 4 = true := by decide +kernel
private theorem line32_1880 : batch plan32 1880 4 = true := by decide +kernel
private theorem line32_1884 : batch plan32 1884 4 = true := by decide +kernel
private theorem line32_1888 : batch plan32 1888 4 = true := by decide +kernel
private theorem line32_1892 : batch plan32 1892 4 = true := by decide +kernel
private theorem line32_1896 : batch plan32 1896 4 = true := by decide +kernel
private theorem line32_1900 : batch plan32 1900 4 = true := by decide +kernel

theorem check32_29 : RangeOK plan32 1856 1904 :=
  (stitch (stitch (stitch (ofBatch line32_1856) (stitch (ofBatch line32_1860) (ofBatch line32_1864))) (stitch (ofBatch line32_1868) (stitch (ofBatch line32_1872) (ofBatch line32_1876)))) (stitch (stitch (ofBatch line32_1880) (stitch (ofBatch line32_1884) (ofBatch line32_1888))) (stitch (ofBatch line32_1892) (stitch (ofBatch line32_1896) (ofBatch line32_1900)))))

#print axioms SunPack.check32_29
end SunPack
