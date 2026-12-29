import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_1912 : batch plan19 1912 3 = true := by decide +kernel
private theorem line19_1915 : batch plan19 1915 3 = true := by decide +kernel
private theorem line19_1918 : batch plan19 1918 3 = true := by decide +kernel
private theorem line19_1921 : batch plan19 1921 3 = true := by decide +kernel
private theorem line19_1924 : batch plan19 1924 3 = true := by decide +kernel
private theorem line19_1927 : batch plan19 1927 3 = true := by decide +kernel
private theorem line19_1930 : batch plan19 1930 3 = true := by decide +kernel
private theorem line19_1933 : batch plan19 1933 3 = true := by decide +kernel
private theorem line19_1936 : batch plan19 1936 3 = true := by decide +kernel
private theorem line19_1939 : batch plan19 1939 3 = true := by decide +kernel
private theorem line19_1942 : batch plan19 1942 3 = true := by decide +kernel
private theorem line19_1945 : batch plan19 1945 3 = true := by decide +kernel

theorem check19_47 : RangeOK plan19 1912 1948 :=
  (stitch (stitch (stitch (ofBatch line19_1912) (stitch (ofBatch line19_1915) (ofBatch line19_1918))) (stitch (ofBatch line19_1921) (stitch (ofBatch line19_1924) (ofBatch line19_1927)))) (stitch (stitch (ofBatch line19_1930) (stitch (ofBatch line19_1933) (ofBatch line19_1936))) (stitch (ofBatch line19_1939) (stitch (ofBatch line19_1942) (ofBatch line19_1945)))))

#print axioms SunPack.check19_47
end SunPack
