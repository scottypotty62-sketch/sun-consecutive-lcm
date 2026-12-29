import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_2848 : batch plan19 2848 3 = true := by decide +kernel
private theorem line19_2851 : batch plan19 2851 3 = true := by decide +kernel
private theorem line19_2854 : batch plan19 2854 3 = true := by decide +kernel
private theorem line19_2857 : batch plan19 2857 3 = true := by decide +kernel
private theorem line19_2860 : batch plan19 2860 3 = true := by decide +kernel
private theorem line19_2863 : batch plan19 2863 3 = true := by decide +kernel
private theorem line19_2866 : batch plan19 2866 3 = true := by decide +kernel
private theorem line19_2869 : batch plan19 2869 3 = true := by decide +kernel
private theorem line19_2872 : batch plan19 2872 3 = true := by decide +kernel
private theorem line19_2875 : batch plan19 2875 3 = true := by decide +kernel
private theorem line19_2878 : batch plan19 2878 3 = true := by decide +kernel
private theorem line19_2881 : batch plan19 2881 3 = true := by decide +kernel

theorem check19_73 : RangeOK plan19 2848 2884 :=
  (stitch (stitch (stitch (ofBatch line19_2848) (stitch (ofBatch line19_2851) (ofBatch line19_2854))) (stitch (ofBatch line19_2857) (stitch (ofBatch line19_2860) (ofBatch line19_2863)))) (stitch (stitch (ofBatch line19_2866) (stitch (ofBatch line19_2869) (ofBatch line19_2872))) (stitch (ofBatch line19_2875) (stitch (ofBatch line19_2878) (ofBatch line19_2881)))))

#print axioms SunPack.check19_73
end SunPack
