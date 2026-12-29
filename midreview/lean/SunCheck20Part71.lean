import SunThin20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_3040 : batch thin20 3040 4 = true := by decide +kernel
private theorem line20_3044 : batch thin20 3044 4 = true := by decide +kernel
private theorem line20_3048 : batch thin20 3048 4 = true := by decide +kernel
private theorem line20_3052 : batch thin20 3052 4 = true := by decide +kernel
private theorem line20_3056 : batch thin20 3056 4 = true := by decide +kernel
private theorem line20_3060 : batch thin20 3060 4 = true := by decide +kernel
private theorem line20_3064 : batch thin20 3064 4 = true := by decide +kernel
private theorem line20_3068 : batch thin20 3068 4 = true := by decide +kernel
private theorem line20_3072 : batch thin20 3072 4 = true := by decide +kernel
private theorem line20_3076 : batch thin20 3076 4 = true := by decide +kernel

theorem check20_71 : RangeOK thin20 3040 3080 :=
  (stitch (stitch (stitch (ofBatch line20_3040) (ofBatch line20_3044)) (stitch (ofBatch line20_3048) (stitch (ofBatch line20_3052) (ofBatch line20_3056)))) (stitch (stitch (ofBatch line20_3060) (ofBatch line20_3064)) (stitch (ofBatch line20_3068) (stitch (ofBatch line20_3072) (ofBatch line20_3076)))))

#print axioms SunPack.check20_71
end SunPack
