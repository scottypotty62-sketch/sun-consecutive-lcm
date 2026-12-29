import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line32_2864 : batch plan32 2864 4 = true := by decide +kernel
private theorem line32_2868 : batch plan32 2868 4 = true := by decide +kernel
private theorem line32_2872 : batch plan32 2872 4 = true := by decide +kernel
private theorem line32_2876 : batch plan32 2876 4 = true := by decide +kernel
private theorem line32_2880 : batch plan32 2880 4 = true := by decide +kernel
private theorem line32_2884 : batch plan32 2884 4 = true := by decide +kernel
private theorem line32_2888 : batch plan32 2888 4 = true := by decide +kernel
private theorem line32_2892 : batch plan32 2892 4 = true := by decide +kernel
private theorem line32_2896 : batch plan32 2896 4 = true := by decide +kernel
private theorem line32_2900 : batch plan32 2900 4 = true := by decide +kernel
private theorem line32_2904 : batch plan32 2904 4 = true := by decide +kernel
private theorem line32_2908 : batch plan32 2908 4 = true := by decide +kernel

theorem check32_50 : RangeOK plan32 2864 2912 :=
  (stitch (stitch (stitch (ofBatch line32_2864) (stitch (ofBatch line32_2868) (ofBatch line32_2872))) (stitch (ofBatch line32_2876) (stitch (ofBatch line32_2880) (ofBatch line32_2884)))) (stitch (stitch (ofBatch line32_2888) (stitch (ofBatch line32_2892) (ofBatch line32_2896))) (stitch (ofBatch line32_2900) (stitch (ofBatch line32_2904) (ofBatch line32_2908)))))

#print axioms SunPack.check32_50
end SunPack
