import SunThin20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_3080 : batch thin20 3080 4 = true := by decide +kernel
private theorem line20_3084 : batch thin20 3084 4 = true := by decide +kernel
private theorem line20_3088 : batch thin20 3088 4 = true := by decide +kernel
private theorem line20_3092 : batch thin20 3092 4 = true := by decide +kernel
private theorem line20_3096 : batch thin20 3096 4 = true := by decide +kernel
private theorem line20_3100 : batch thin20 3100 4 = true := by decide +kernel
private theorem line20_3104 : batch thin20 3104 4 = true := by decide +kernel
private theorem line20_3108 : batch thin20 3108 4 = true := by decide +kernel
private theorem line20_3112 : batch thin20 3112 4 = true := by decide +kernel
private theorem line20_3116 : batch thin20 3116 4 = true := by decide +kernel

theorem check20_72 : RangeOK thin20 3080 3120 :=
  (stitch (stitch (stitch (ofBatch line20_3080) (ofBatch line20_3084)) (stitch (ofBatch line20_3088) (stitch (ofBatch line20_3092) (ofBatch line20_3096)))) (stitch (stitch (ofBatch line20_3100) (ofBatch line20_3104)) (stitch (ofBatch line20_3108) (stitch (ofBatch line20_3112) (ofBatch line20_3116)))))

#print axioms SunPack.check20_72
end SunPack
