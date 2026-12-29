import SunThin20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_1840 : batch thin20 1840 4 = true := by decide +kernel
private theorem line20_1844 : batch thin20 1844 4 = true := by decide +kernel
private theorem line20_1848 : batch thin20 1848 4 = true := by decide +kernel
private theorem line20_1852 : batch thin20 1852 4 = true := by decide +kernel
private theorem line20_1856 : batch thin20 1856 4 = true := by decide +kernel
private theorem line20_1860 : batch thin20 1860 4 = true := by decide +kernel
private theorem line20_1864 : batch thin20 1864 4 = true := by decide +kernel
private theorem line20_1868 : batch thin20 1868 4 = true := by decide +kernel
private theorem line20_1872 : batch thin20 1872 4 = true := by decide +kernel
private theorem line20_1876 : batch thin20 1876 4 = true := by decide +kernel

theorem check20_41 : RangeOK thin20 1840 1880 :=
  (stitch (stitch (stitch (ofBatch line20_1840) (ofBatch line20_1844)) (stitch (ofBatch line20_1848) (stitch (ofBatch line20_1852) (ofBatch line20_1856)))) (stitch (stitch (ofBatch line20_1860) (ofBatch line20_1864)) (stitch (ofBatch line20_1868) (stitch (ofBatch line20_1872) (ofBatch line20_1876)))))

#print axioms SunPack.check20_41
end SunPack
