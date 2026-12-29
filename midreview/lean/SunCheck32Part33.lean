import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line32_2048 : batch plan32 2048 4 = true := by decide +kernel
private theorem line32_2052 : batch plan32 2052 4 = true := by decide +kernel
private theorem line32_2056 : batch plan32 2056 4 = true := by decide +kernel
private theorem line32_2060 : batch plan32 2060 4 = true := by decide +kernel
private theorem line32_2064 : batch plan32 2064 4 = true := by decide +kernel
private theorem line32_2068 : batch plan32 2068 4 = true := by decide +kernel
private theorem line32_2072 : batch plan32 2072 4 = true := by decide +kernel
private theorem line32_2076 : batch plan32 2076 4 = true := by decide +kernel
private theorem line32_2080 : batch plan32 2080 4 = true := by decide +kernel
private theorem line32_2084 : batch plan32 2084 4 = true := by decide +kernel
private theorem line32_2088 : batch plan32 2088 4 = true := by decide +kernel
private theorem line32_2092 : batch plan32 2092 4 = true := by decide +kernel

theorem check32_33 : RangeOK plan32 2048 2096 :=
  (stitch (stitch (stitch (ofBatch line32_2048) (stitch (ofBatch line32_2052) (ofBatch line32_2056))) (stitch (ofBatch line32_2060) (stitch (ofBatch line32_2064) (ofBatch line32_2068)))) (stitch (stitch (ofBatch line32_2072) (stitch (ofBatch line32_2076) (ofBatch line32_2080))) (stitch (ofBatch line32_2084) (stitch (ofBatch line32_2088) (ofBatch line32_2092)))))

#print axioms SunPack.check32_33
end SunPack
