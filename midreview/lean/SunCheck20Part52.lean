import SunThin20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_2280 : batch thin20 2280 4 = true := by decide +kernel
private theorem line20_2284 : batch thin20 2284 4 = true := by decide +kernel
private theorem line20_2288 : batch thin20 2288 4 = true := by decide +kernel
private theorem line20_2292 : batch thin20 2292 4 = true := by decide +kernel
private theorem line20_2296 : batch thin20 2296 4 = true := by decide +kernel
private theorem line20_2300 : batch thin20 2300 4 = true := by decide +kernel
private theorem line20_2304 : batch thin20 2304 4 = true := by decide +kernel
private theorem line20_2308 : batch thin20 2308 4 = true := by decide +kernel
private theorem line20_2312 : batch thin20 2312 4 = true := by decide +kernel
private theorem line20_2316 : batch thin20 2316 4 = true := by decide +kernel

theorem check20_52 : RangeOK thin20 2280 2320 :=
  (stitch (stitch (stitch (ofBatch line20_2280) (ofBatch line20_2284)) (stitch (ofBatch line20_2288) (stitch (ofBatch line20_2292) (ofBatch line20_2296)))) (stitch (stitch (ofBatch line20_2300) (ofBatch line20_2304)) (stitch (ofBatch line20_2308) (stitch (ofBatch line20_2312) (ofBatch line20_2316)))))

#print axioms SunPack.check20_52
end SunPack
