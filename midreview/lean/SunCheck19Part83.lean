import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_3208 : batch plan19 3208 3 = true := by decide +kernel
private theorem line19_3211 : batch plan19 3211 3 = true := by decide +kernel
private theorem line19_3214 : batch plan19 3214 3 = true := by decide +kernel
private theorem line19_3217 : batch plan19 3217 3 = true := by decide +kernel
private theorem line19_3220 : batch plan19 3220 3 = true := by decide +kernel
private theorem line19_3223 : batch plan19 3223 3 = true := by decide +kernel
private theorem line19_3226 : batch plan19 3226 3 = true := by decide +kernel
private theorem line19_3229 : batch plan19 3229 3 = true := by decide +kernel
private theorem line19_3232 : batch plan19 3232 3 = true := by decide +kernel
private theorem line19_3235 : batch plan19 3235 3 = true := by decide +kernel
private theorem line19_3238 : batch plan19 3238 3 = true := by decide +kernel
private theorem line19_3241 : batch plan19 3241 3 = true := by decide +kernel

theorem check19_83 : RangeOK plan19 3208 3244 :=
  (stitch (stitch (stitch (ofBatch line19_3208) (stitch (ofBatch line19_3211) (ofBatch line19_3214))) (stitch (ofBatch line19_3217) (stitch (ofBatch line19_3220) (ofBatch line19_3223)))) (stitch (stitch (ofBatch line19_3226) (stitch (ofBatch line19_3229) (ofBatch line19_3232))) (stitch (ofBatch line19_3235) (stitch (ofBatch line19_3238) (ofBatch line19_3241)))))

#print axioms SunPack.check19_83
end SunPack
