import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_2020 : batch plan19 2020 3 = true := by decide +kernel
private theorem line19_2023 : batch plan19 2023 3 = true := by decide +kernel
private theorem line19_2026 : batch plan19 2026 3 = true := by decide +kernel
private theorem line19_2029 : batch plan19 2029 3 = true := by decide +kernel
private theorem line19_2032 : batch plan19 2032 3 = true := by decide +kernel
private theorem line19_2035 : batch plan19 2035 3 = true := by decide +kernel
private theorem line19_2038 : batch plan19 2038 3 = true := by decide +kernel
private theorem line19_2041 : batch plan19 2041 3 = true := by decide +kernel
private theorem line19_2044 : batch plan19 2044 3 = true := by decide +kernel
private theorem line19_2047 : batch plan19 2047 3 = true := by decide +kernel
private theorem line19_2050 : batch plan19 2050 3 = true := by decide +kernel
private theorem line19_2053 : batch plan19 2053 3 = true := by decide +kernel

theorem check19_50 : RangeOK plan19 2020 2056 :=
  (stitch (stitch (stitch (ofBatch line19_2020) (stitch (ofBatch line19_2023) (ofBatch line19_2026))) (stitch (ofBatch line19_2029) (stitch (ofBatch line19_2032) (ofBatch line19_2035)))) (stitch (stitch (ofBatch line19_2038) (stitch (ofBatch line19_2041) (ofBatch line19_2044))) (stitch (ofBatch line19_2047) (stitch (ofBatch line19_2050) (ofBatch line19_2053)))))

#print axioms SunPack.check19_50
end SunPack
