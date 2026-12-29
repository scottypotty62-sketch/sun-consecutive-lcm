import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_3100 : batch plan19 3100 3 = true := by decide +kernel
private theorem line19_3103 : batch plan19 3103 3 = true := by decide +kernel
private theorem line19_3106 : batch plan19 3106 3 = true := by decide +kernel
private theorem line19_3109 : batch plan19 3109 3 = true := by decide +kernel
private theorem line19_3112 : batch plan19 3112 3 = true := by decide +kernel
private theorem line19_3115 : batch plan19 3115 3 = true := by decide +kernel
private theorem line19_3118 : batch plan19 3118 3 = true := by decide +kernel
private theorem line19_3121 : batch plan19 3121 3 = true := by decide +kernel
private theorem line19_3124 : batch plan19 3124 3 = true := by decide +kernel
private theorem line19_3127 : batch plan19 3127 3 = true := by decide +kernel
private theorem line19_3130 : batch plan19 3130 3 = true := by decide +kernel
private theorem line19_3133 : batch plan19 3133 3 = true := by decide +kernel

theorem check19_80 : RangeOK plan19 3100 3136 :=
  (stitch (stitch (stitch (ofBatch line19_3100) (stitch (ofBatch line19_3103) (ofBatch line19_3106))) (stitch (ofBatch line19_3109) (stitch (ofBatch line19_3112) (ofBatch line19_3115)))) (stitch (stitch (ofBatch line19_3118) (stitch (ofBatch line19_3121) (ofBatch line19_3124))) (stitch (ofBatch line19_3127) (stitch (ofBatch line19_3130) (ofBatch line19_3133)))))

#print axioms SunPack.check19_80
end SunPack
