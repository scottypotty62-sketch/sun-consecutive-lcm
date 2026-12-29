import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_1876 : batch plan19 1876 3 = true := by decide +kernel
private theorem line19_1879 : batch plan19 1879 3 = true := by decide +kernel
private theorem line19_1882 : batch plan19 1882 3 = true := by decide +kernel
private theorem line19_1885 : batch plan19 1885 3 = true := by decide +kernel
private theorem line19_1888 : batch plan19 1888 3 = true := by decide +kernel
private theorem line19_1891 : batch plan19 1891 3 = true := by decide +kernel
private theorem line19_1894 : batch plan19 1894 3 = true := by decide +kernel
private theorem line19_1897 : batch plan19 1897 3 = true := by decide +kernel
private theorem line19_1900 : batch plan19 1900 3 = true := by decide +kernel
private theorem line19_1903 : batch plan19 1903 3 = true := by decide +kernel
private theorem line19_1906 : batch plan19 1906 3 = true := by decide +kernel
private theorem line19_1909 : batch plan19 1909 3 = true := by decide +kernel

theorem check19_46 : RangeOK plan19 1876 1912 :=
  (stitch (stitch (stitch (ofBatch line19_1876) (stitch (ofBatch line19_1879) (ofBatch line19_1882))) (stitch (ofBatch line19_1885) (stitch (ofBatch line19_1888) (ofBatch line19_1891)))) (stitch (stitch (ofBatch line19_1894) (stitch (ofBatch line19_1897) (ofBatch line19_1900))) (stitch (ofBatch line19_1903) (stitch (ofBatch line19_1906) (ofBatch line19_1909)))))

#print axioms SunPack.check19_46
end SunPack
