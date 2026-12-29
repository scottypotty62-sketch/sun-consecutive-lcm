import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line32_2768 : batch plan32 2768 4 = true := by decide +kernel
private theorem line32_2772 : batch plan32 2772 4 = true := by decide +kernel
private theorem line32_2776 : batch plan32 2776 4 = true := by decide +kernel
private theorem line32_2780 : batch plan32 2780 4 = true := by decide +kernel
private theorem line32_2784 : batch plan32 2784 4 = true := by decide +kernel
private theorem line32_2788 : batch plan32 2788 4 = true := by decide +kernel
private theorem line32_2792 : batch plan32 2792 4 = true := by decide +kernel
private theorem line32_2796 : batch plan32 2796 4 = true := by decide +kernel
private theorem line32_2800 : batch plan32 2800 4 = true := by decide +kernel
private theorem line32_2804 : batch plan32 2804 4 = true := by decide +kernel
private theorem line32_2808 : batch plan32 2808 4 = true := by decide +kernel
private theorem line32_2812 : batch plan32 2812 4 = true := by decide +kernel

theorem check32_48 : RangeOK plan32 2768 2816 :=
  (stitch (stitch (stitch (ofBatch line32_2768) (stitch (ofBatch line32_2772) (ofBatch line32_2776))) (stitch (ofBatch line32_2780) (stitch (ofBatch line32_2784) (ofBatch line32_2788)))) (stitch (stitch (ofBatch line32_2792) (stitch (ofBatch line32_2796) (ofBatch line32_2800))) (stitch (ofBatch line32_2804) (stitch (ofBatch line32_2808) (ofBatch line32_2812)))))

#print axioms SunPack.check32_48
end SunPack
