import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line32_1904 : batch plan32 1904 4 = true := by decide +kernel
private theorem line32_1908 : batch plan32 1908 4 = true := by decide +kernel
private theorem line32_1912 : batch plan32 1912 4 = true := by decide +kernel
private theorem line32_1916 : batch plan32 1916 4 = true := by decide +kernel
private theorem line32_1920 : batch plan32 1920 4 = true := by decide +kernel
private theorem line32_1924 : batch plan32 1924 4 = true := by decide +kernel
private theorem line32_1928 : batch plan32 1928 4 = true := by decide +kernel
private theorem line32_1932 : batch plan32 1932 4 = true := by decide +kernel
private theorem line32_1936 : batch plan32 1936 4 = true := by decide +kernel
private theorem line32_1940 : batch plan32 1940 4 = true := by decide +kernel
private theorem line32_1944 : batch plan32 1944 4 = true := by decide +kernel
private theorem line32_1948 : batch plan32 1948 4 = true := by decide +kernel

theorem check32_30 : RangeOK plan32 1904 1952 :=
  (stitch (stitch (stitch (ofBatch line32_1904) (stitch (ofBatch line32_1908) (ofBatch line32_1912))) (stitch (ofBatch line32_1916) (stitch (ofBatch line32_1920) (ofBatch line32_1924)))) (stitch (stitch (ofBatch line32_1928) (stitch (ofBatch line32_1932) (ofBatch line32_1936))) (stitch (ofBatch line32_1940) (stitch (ofBatch line32_1944) (ofBatch line32_1948)))))

#print axioms SunPack.check32_30
end SunPack
