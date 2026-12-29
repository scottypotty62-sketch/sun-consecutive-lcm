import SunThin20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_1880 : batch thin20 1880 4 = true := by decide +kernel
private theorem line20_1884 : batch thin20 1884 4 = true := by decide +kernel
private theorem line20_1888 : batch thin20 1888 4 = true := by decide +kernel
private theorem line20_1892 : batch thin20 1892 4 = true := by decide +kernel
private theorem line20_1896 : batch thin20 1896 4 = true := by decide +kernel
private theorem line20_1900 : batch thin20 1900 4 = true := by decide +kernel
private theorem line20_1904 : batch thin20 1904 4 = true := by decide +kernel
private theorem line20_1908 : batch thin20 1908 4 = true := by decide +kernel
private theorem line20_1912 : batch thin20 1912 4 = true := by decide +kernel
private theorem line20_1916 : batch thin20 1916 4 = true := by decide +kernel

theorem check20_42 : RangeOK thin20 1880 1920 :=
  (stitch (stitch (stitch (ofBatch line20_1880) (ofBatch line20_1884)) (stitch (ofBatch line20_1888) (stitch (ofBatch line20_1892) (ofBatch line20_1896)))) (stitch (stitch (ofBatch line20_1900) (ofBatch line20_1904)) (stitch (ofBatch line20_1908) (stitch (ofBatch line20_1912) (ofBatch line20_1916)))))

#print axioms SunPack.check20_42
end SunPack
