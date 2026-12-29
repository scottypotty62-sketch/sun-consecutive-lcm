import SunThin20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_2240 : batch thin20 2240 4 = true := by decide +kernel
private theorem line20_2244 : batch thin20 2244 4 = true := by decide +kernel
private theorem line20_2248 : batch thin20 2248 4 = true := by decide +kernel
private theorem line20_2252 : batch thin20 2252 4 = true := by decide +kernel
private theorem line20_2256 : batch thin20 2256 4 = true := by decide +kernel
private theorem line20_2260 : batch thin20 2260 4 = true := by decide +kernel
private theorem line20_2264 : batch thin20 2264 4 = true := by decide +kernel
private theorem line20_2268 : batch thin20 2268 4 = true := by decide +kernel
private theorem line20_2272 : batch thin20 2272 4 = true := by decide +kernel
private theorem line20_2276 : batch thin20 2276 4 = true := by decide +kernel

theorem check20_51 : RangeOK thin20 2240 2280 :=
  (stitch (stitch (stitch (ofBatch line20_2240) (ofBatch line20_2244)) (stitch (ofBatch line20_2248) (stitch (ofBatch line20_2252) (ofBatch line20_2256)))) (stitch (stitch (ofBatch line20_2260) (ofBatch line20_2264)) (stitch (ofBatch line20_2268) (stitch (ofBatch line20_2272) (ofBatch line20_2276)))))

#print axioms SunPack.check20_51
end SunPack
