import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line32_2240 : batch plan32 2240 4 = true := by decide +kernel
private theorem line32_2244 : batch plan32 2244 4 = true := by decide +kernel
private theorem line32_2248 : batch plan32 2248 4 = true := by decide +kernel
private theorem line32_2252 : batch plan32 2252 4 = true := by decide +kernel
private theorem line32_2256 : batch plan32 2256 4 = true := by decide +kernel
private theorem line32_2260 : batch plan32 2260 4 = true := by decide +kernel
private theorem line32_2264 : batch plan32 2264 4 = true := by decide +kernel
private theorem line32_2268 : batch plan32 2268 4 = true := by decide +kernel
private theorem line32_2272 : batch plan32 2272 4 = true := by decide +kernel
private theorem line32_2276 : batch plan32 2276 4 = true := by decide +kernel
private theorem line32_2280 : batch plan32 2280 4 = true := by decide +kernel
private theorem line32_2284 : batch plan32 2284 4 = true := by decide +kernel

theorem check32_37 : RangeOK plan32 2240 2288 :=
  (stitch (stitch (stitch (ofBatch line32_2240) (stitch (ofBatch line32_2244) (ofBatch line32_2248))) (stitch (ofBatch line32_2252) (stitch (ofBatch line32_2256) (ofBatch line32_2260)))) (stitch (stitch (ofBatch line32_2264) (stitch (ofBatch line32_2268) (ofBatch line32_2272))) (stitch (ofBatch line32_2276) (stitch (ofBatch line32_2280) (ofBatch line32_2284)))))

#print axioms SunPack.check32_37
end SunPack
