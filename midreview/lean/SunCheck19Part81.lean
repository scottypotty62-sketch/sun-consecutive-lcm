import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_3136 : batch plan19 3136 3 = true := by decide +kernel
private theorem line19_3139 : batch plan19 3139 3 = true := by decide +kernel
private theorem line19_3142 : batch plan19 3142 3 = true := by decide +kernel
private theorem line19_3145 : batch plan19 3145 3 = true := by decide +kernel
private theorem line19_3148 : batch plan19 3148 3 = true := by decide +kernel
private theorem line19_3151 : batch plan19 3151 3 = true := by decide +kernel
private theorem line19_3154 : batch plan19 3154 3 = true := by decide +kernel
private theorem line19_3157 : batch plan19 3157 3 = true := by decide +kernel
private theorem line19_3160 : batch plan19 3160 3 = true := by decide +kernel
private theorem line19_3163 : batch plan19 3163 3 = true := by decide +kernel
private theorem line19_3166 : batch plan19 3166 3 = true := by decide +kernel
private theorem line19_3169 : batch plan19 3169 3 = true := by decide +kernel

theorem check19_81 : RangeOK plan19 3136 3172 :=
  (stitch (stitch (stitch (ofBatch line19_3136) (stitch (ofBatch line19_3139) (ofBatch line19_3142))) (stitch (ofBatch line19_3145) (stitch (ofBatch line19_3148) (ofBatch line19_3151)))) (stitch (stitch (ofBatch line19_3154) (stitch (ofBatch line19_3157) (ofBatch line19_3160))) (stitch (ofBatch line19_3163) (stitch (ofBatch line19_3166) (ofBatch line19_3169)))))

#print axioms SunPack.check19_81
end SunPack
