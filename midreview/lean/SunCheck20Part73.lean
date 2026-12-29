import SunThin20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_3120 : batch thin20 3120 4 = true := by decide +kernel
private theorem line20_3124 : batch thin20 3124 4 = true := by decide +kernel
private theorem line20_3128 : batch thin20 3128 4 = true := by decide +kernel
private theorem line20_3132 : batch thin20 3132 4 = true := by decide +kernel
private theorem line20_3136 : batch thin20 3136 4 = true := by decide +kernel
private theorem line20_3140 : batch thin20 3140 4 = true := by decide +kernel
private theorem line20_3144 : batch thin20 3144 4 = true := by decide +kernel
private theorem line20_3148 : batch thin20 3148 4 = true := by decide +kernel
private theorem line20_3152 : batch thin20 3152 4 = true := by decide +kernel
private theorem line20_3156 : batch thin20 3156 4 = true := by decide +kernel

theorem check20_73 : RangeOK thin20 3120 3160 :=
  (stitch (stitch (stitch (ofBatch line20_3120) (ofBatch line20_3124)) (stitch (ofBatch line20_3128) (stitch (ofBatch line20_3132) (ofBatch line20_3136)))) (stitch (stitch (ofBatch line20_3140) (ofBatch line20_3144)) (stitch (ofBatch line20_3148) (stitch (ofBatch line20_3152) (ofBatch line20_3156)))))

#print axioms SunPack.check20_73
end SunPack
