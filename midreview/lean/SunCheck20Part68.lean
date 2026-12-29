import SunThin20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_2920 : batch thin20 2920 4 = true := by decide +kernel
private theorem line20_2924 : batch thin20 2924 4 = true := by decide +kernel
private theorem line20_2928 : batch thin20 2928 4 = true := by decide +kernel
private theorem line20_2932 : batch thin20 2932 4 = true := by decide +kernel
private theorem line20_2936 : batch thin20 2936 4 = true := by decide +kernel
private theorem line20_2940 : batch thin20 2940 4 = true := by decide +kernel
private theorem line20_2944 : batch thin20 2944 4 = true := by decide +kernel
private theorem line20_2948 : batch thin20 2948 4 = true := by decide +kernel
private theorem line20_2952 : batch thin20 2952 4 = true := by decide +kernel
private theorem line20_2956 : batch thin20 2956 4 = true := by decide +kernel

theorem check20_68 : RangeOK thin20 2920 2960 :=
  (stitch (stitch (stitch (ofBatch line20_2920) (ofBatch line20_2924)) (stitch (ofBatch line20_2928) (stitch (ofBatch line20_2932) (ofBatch line20_2936)))) (stitch (stitch (ofBatch line20_2940) (ofBatch line20_2944)) (stitch (ofBatch line20_2948) (stitch (ofBatch line20_2952) (ofBatch line20_2956)))))

#print axioms SunPack.check20_68
end SunPack
