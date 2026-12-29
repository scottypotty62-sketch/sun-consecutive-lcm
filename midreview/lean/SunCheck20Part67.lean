import SunThin20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_2880 : batch thin20 2880 4 = true := by decide +kernel
private theorem line20_2884 : batch thin20 2884 4 = true := by decide +kernel
private theorem line20_2888 : batch thin20 2888 4 = true := by decide +kernel
private theorem line20_2892 : batch thin20 2892 4 = true := by decide +kernel
private theorem line20_2896 : batch thin20 2896 4 = true := by decide +kernel
private theorem line20_2900 : batch thin20 2900 4 = true := by decide +kernel
private theorem line20_2904 : batch thin20 2904 4 = true := by decide +kernel
private theorem line20_2908 : batch thin20 2908 4 = true := by decide +kernel
private theorem line20_2912 : batch thin20 2912 4 = true := by decide +kernel
private theorem line20_2916 : batch thin20 2916 4 = true := by decide +kernel

theorem check20_67 : RangeOK thin20 2880 2920 :=
  (stitch (stitch (stitch (ofBatch line20_2880) (ofBatch line20_2884)) (stitch (ofBatch line20_2888) (stitch (ofBatch line20_2892) (ofBatch line20_2896)))) (stitch (stitch (ofBatch line20_2900) (ofBatch line20_2904)) (stitch (ofBatch line20_2908) (stitch (ofBatch line20_2912) (ofBatch line20_2916)))))

#print axioms SunPack.check20_67
end SunPack
