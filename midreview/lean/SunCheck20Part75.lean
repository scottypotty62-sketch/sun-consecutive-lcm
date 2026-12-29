import SunThin20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_3200 : batch thin20 3200 4 = true := by decide +kernel
private theorem line20_3204 : batch thin20 3204 4 = true := by decide +kernel
private theorem line20_3208 : batch thin20 3208 4 = true := by decide +kernel
private theorem line20_3212 : batch thin20 3212 4 = true := by decide +kernel
private theorem line20_3216 : batch thin20 3216 4 = true := by decide +kernel
private theorem line20_3220 : batch thin20 3220 4 = true := by decide +kernel
private theorem line20_3224 : batch thin20 3224 4 = true := by decide +kernel
private theorem line20_3228 : batch thin20 3228 4 = true := by decide +kernel
private theorem line20_3232 : batch thin20 3232 4 = true := by decide +kernel
private theorem line20_3236 : batch thin20 3236 4 = true := by decide +kernel

theorem check20_75 : RangeOK thin20 3200 3240 :=
  (stitch (stitch (stitch (ofBatch line20_3200) (ofBatch line20_3204)) (stitch (ofBatch line20_3208) (stitch (ofBatch line20_3212) (ofBatch line20_3216)))) (stitch (stitch (ofBatch line20_3220) (ofBatch line20_3224)) (stitch (ofBatch line20_3228) (stitch (ofBatch line20_3232) (ofBatch line20_3236)))))

#print axioms SunPack.check20_75
end SunPack
