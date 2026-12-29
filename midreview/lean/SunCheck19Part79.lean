import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_3064 : batch plan19 3064 3 = true := by decide +kernel
private theorem line19_3067 : batch plan19 3067 3 = true := by decide +kernel
private theorem line19_3070 : batch plan19 3070 3 = true := by decide +kernel
private theorem line19_3073 : batch plan19 3073 3 = true := by decide +kernel
private theorem line19_3076 : batch plan19 3076 3 = true := by decide +kernel
private theorem line19_3079 : batch plan19 3079 3 = true := by decide +kernel
private theorem line19_3082 : batch plan19 3082 3 = true := by decide +kernel
private theorem line19_3085 : batch plan19 3085 3 = true := by decide +kernel
private theorem line19_3088 : batch plan19 3088 3 = true := by decide +kernel
private theorem line19_3091 : batch plan19 3091 3 = true := by decide +kernel
private theorem line19_3094 : batch plan19 3094 3 = true := by decide +kernel
private theorem line19_3097 : batch plan19 3097 3 = true := by decide +kernel

theorem check19_79 : RangeOK plan19 3064 3100 :=
  (stitch (stitch (stitch (ofBatch line19_3064) (stitch (ofBatch line19_3067) (ofBatch line19_3070))) (stitch (ofBatch line19_3073) (stitch (ofBatch line19_3076) (ofBatch line19_3079)))) (stitch (stitch (ofBatch line19_3082) (stitch (ofBatch line19_3085) (ofBatch line19_3088))) (stitch (ofBatch line19_3091) (stitch (ofBatch line19_3094) (ofBatch line19_3097)))))

#print axioms SunPack.check19_79
end SunPack
