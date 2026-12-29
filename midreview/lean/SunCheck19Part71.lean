import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_2776 : batch plan19 2776 3 = true := by decide +kernel
private theorem line19_2779 : batch plan19 2779 3 = true := by decide +kernel
private theorem line19_2782 : batch plan19 2782 3 = true := by decide +kernel
private theorem line19_2785 : batch plan19 2785 3 = true := by decide +kernel
private theorem line19_2788 : batch plan19 2788 3 = true := by decide +kernel
private theorem line19_2791 : batch plan19 2791 3 = true := by decide +kernel
private theorem line19_2794 : batch plan19 2794 3 = true := by decide +kernel
private theorem line19_2797 : batch plan19 2797 3 = true := by decide +kernel
private theorem line19_2800 : batch plan19 2800 3 = true := by decide +kernel
private theorem line19_2803 : batch plan19 2803 3 = true := by decide +kernel
private theorem line19_2806 : batch plan19 2806 3 = true := by decide +kernel
private theorem line19_2809 : batch plan19 2809 3 = true := by decide +kernel

theorem check19_71 : RangeOK plan19 2776 2812 :=
  (stitch (stitch (stitch (ofBatch line19_2776) (stitch (ofBatch line19_2779) (ofBatch line19_2782))) (stitch (ofBatch line19_2785) (stitch (ofBatch line19_2788) (ofBatch line19_2791)))) (stitch (stitch (ofBatch line19_2794) (stitch (ofBatch line19_2797) (ofBatch line19_2800))) (stitch (ofBatch line19_2803) (stitch (ofBatch line19_2806) (ofBatch line19_2809)))))

#print axioms SunPack.check19_71
end SunPack
