import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line32_2000 : batch plan32 2000 4 = true := by decide +kernel
private theorem line32_2004 : batch plan32 2004 4 = true := by decide +kernel
private theorem line32_2008 : batch plan32 2008 4 = true := by decide +kernel
private theorem line32_2012 : batch plan32 2012 4 = true := by decide +kernel
private theorem line32_2016 : batch plan32 2016 4 = true := by decide +kernel
private theorem line32_2020 : batch plan32 2020 4 = true := by decide +kernel
private theorem line32_2024 : batch plan32 2024 4 = true := by decide +kernel
private theorem line32_2028 : batch plan32 2028 4 = true := by decide +kernel
private theorem line32_2032 : batch plan32 2032 4 = true := by decide +kernel
private theorem line32_2036 : batch plan32 2036 4 = true := by decide +kernel
private theorem line32_2040 : batch plan32 2040 4 = true := by decide +kernel
private theorem line32_2044 : batch plan32 2044 4 = true := by decide +kernel

theorem check32_32 : RangeOK plan32 2000 2048 :=
  (stitch (stitch (stitch (ofBatch line32_2000) (stitch (ofBatch line32_2004) (ofBatch line32_2008))) (stitch (ofBatch line32_2012) (stitch (ofBatch line32_2016) (ofBatch line32_2020)))) (stitch (stitch (ofBatch line32_2024) (stitch (ofBatch line32_2028) (ofBatch line32_2032))) (stitch (ofBatch line32_2036) (stitch (ofBatch line32_2040) (ofBatch line32_2044)))))

#print axioms SunPack.check32_32
end SunPack
