import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_3028 : batch plan19 3028 3 = true := by decide +kernel
private theorem line19_3031 : batch plan19 3031 3 = true := by decide +kernel
private theorem line19_3034 : batch plan19 3034 3 = true := by decide +kernel
private theorem line19_3037 : batch plan19 3037 3 = true := by decide +kernel
private theorem line19_3040 : batch plan19 3040 3 = true := by decide +kernel
private theorem line19_3043 : batch plan19 3043 3 = true := by decide +kernel
private theorem line19_3046 : batch plan19 3046 3 = true := by decide +kernel
private theorem line19_3049 : batch plan19 3049 3 = true := by decide +kernel
private theorem line19_3052 : batch plan19 3052 3 = true := by decide +kernel
private theorem line19_3055 : batch plan19 3055 3 = true := by decide +kernel
private theorem line19_3058 : batch plan19 3058 3 = true := by decide +kernel
private theorem line19_3061 : batch plan19 3061 3 = true := by decide +kernel

theorem check19_78 : RangeOK plan19 3028 3064 :=
  (stitch (stitch (stitch (ofBatch line19_3028) (stitch (ofBatch line19_3031) (ofBatch line19_3034))) (stitch (ofBatch line19_3037) (stitch (ofBatch line19_3040) (ofBatch line19_3043)))) (stitch (stitch (ofBatch line19_3046) (stitch (ofBatch line19_3049) (ofBatch line19_3052))) (stitch (ofBatch line19_3055) (stitch (ofBatch line19_3058) (ofBatch line19_3061)))))

#print axioms SunPack.check19_78
end SunPack
