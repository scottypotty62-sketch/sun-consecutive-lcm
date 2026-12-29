import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_2812 : batch plan19 2812 3 = true := by decide +kernel
private theorem line19_2815 : batch plan19 2815 3 = true := by decide +kernel
private theorem line19_2818 : batch plan19 2818 3 = true := by decide +kernel
private theorem line19_2821 : batch plan19 2821 3 = true := by decide +kernel
private theorem line19_2824 : batch plan19 2824 3 = true := by decide +kernel
private theorem line19_2827 : batch plan19 2827 3 = true := by decide +kernel
private theorem line19_2830 : batch plan19 2830 3 = true := by decide +kernel
private theorem line19_2833 : batch plan19 2833 3 = true := by decide +kernel
private theorem line19_2836 : batch plan19 2836 3 = true := by decide +kernel
private theorem line19_2839 : batch plan19 2839 3 = true := by decide +kernel
private theorem line19_2842 : batch plan19 2842 3 = true := by decide +kernel
private theorem line19_2845 : batch plan19 2845 3 = true := by decide +kernel

theorem check19_72 : RangeOK plan19 2812 2848 :=
  (stitch (stitch (stitch (ofBatch line19_2812) (stitch (ofBatch line19_2815) (ofBatch line19_2818))) (stitch (ofBatch line19_2821) (stitch (ofBatch line19_2824) (ofBatch line19_2827)))) (stitch (stitch (ofBatch line19_2830) (stitch (ofBatch line19_2833) (ofBatch line19_2836))) (stitch (ofBatch line19_2839) (stitch (ofBatch line19_2842) (ofBatch line19_2845)))))

#print axioms SunPack.check19_72
end SunPack
