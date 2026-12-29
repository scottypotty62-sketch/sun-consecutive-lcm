import SunThin20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_2200 : batch thin20 2200 4 = true := by decide +kernel
private theorem line20_2204 : batch thin20 2204 4 = true := by decide +kernel
private theorem line20_2208 : batch thin20 2208 4 = true := by decide +kernel
private theorem line20_2212 : batch thin20 2212 4 = true := by decide +kernel
private theorem line20_2216 : batch thin20 2216 4 = true := by decide +kernel
private theorem line20_2220 : batch thin20 2220 4 = true := by decide +kernel
private theorem line20_2224 : batch thin20 2224 4 = true := by decide +kernel
private theorem line20_2228 : batch thin20 2228 4 = true := by decide +kernel
private theorem line20_2232 : batch thin20 2232 4 = true := by decide +kernel
private theorem line20_2236 : batch thin20 2236 4 = true := by decide +kernel

theorem check20_50 : RangeOK thin20 2200 2240 :=
  (stitch (stitch (stitch (ofBatch line20_2200) (ofBatch line20_2204)) (stitch (ofBatch line20_2208) (stitch (ofBatch line20_2212) (ofBatch line20_2216)))) (stitch (stitch (ofBatch line20_2220) (ofBatch line20_2224)) (stitch (ofBatch line20_2228) (stitch (ofBatch line20_2232) (ofBatch line20_2236)))))

#print axioms SunPack.check20_50
end SunPack
