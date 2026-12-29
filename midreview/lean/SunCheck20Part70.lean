import SunThin20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_3000 : batch thin20 3000 4 = true := by decide +kernel
private theorem line20_3004 : batch thin20 3004 4 = true := by decide +kernel
private theorem line20_3008 : batch thin20 3008 4 = true := by decide +kernel
private theorem line20_3012 : batch thin20 3012 4 = true := by decide +kernel
private theorem line20_3016 : batch thin20 3016 4 = true := by decide +kernel
private theorem line20_3020 : batch thin20 3020 4 = true := by decide +kernel
private theorem line20_3024 : batch thin20 3024 4 = true := by decide +kernel
private theorem line20_3028 : batch thin20 3028 4 = true := by decide +kernel
private theorem line20_3032 : batch thin20 3032 4 = true := by decide +kernel
private theorem line20_3036 : batch thin20 3036 4 = true := by decide +kernel

theorem check20_70 : RangeOK thin20 3000 3040 :=
  (stitch (stitch (stitch (ofBatch line20_3000) (ofBatch line20_3004)) (stitch (ofBatch line20_3008) (stitch (ofBatch line20_3012) (ofBatch line20_3016)))) (stitch (stitch (ofBatch line20_3020) (ofBatch line20_3024)) (stitch (ofBatch line20_3028) (stitch (ofBatch line20_3032) (ofBatch line20_3036)))))

#print axioms SunPack.check20_70
end SunPack
