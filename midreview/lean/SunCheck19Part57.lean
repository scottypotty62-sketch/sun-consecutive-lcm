import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_2272 : batch plan19 2272 3 = true := by decide +kernel
private theorem line19_2275 : batch plan19 2275 3 = true := by decide +kernel
private theorem line19_2278 : batch plan19 2278 3 = true := by decide +kernel
private theorem line19_2281 : batch plan19 2281 3 = true := by decide +kernel
private theorem line19_2284 : batch plan19 2284 3 = true := by decide +kernel
private theorem line19_2287 : batch plan19 2287 3 = true := by decide +kernel
private theorem line19_2290 : batch plan19 2290 3 = true := by decide +kernel
private theorem line19_2293 : batch plan19 2293 3 = true := by decide +kernel
private theorem line19_2296 : batch plan19 2296 3 = true := by decide +kernel
private theorem line19_2299 : batch plan19 2299 3 = true := by decide +kernel
private theorem line19_2302 : batch plan19 2302 3 = true := by decide +kernel
private theorem line19_2305 : batch plan19 2305 3 = true := by decide +kernel

theorem check19_57 : RangeOK plan19 2272 2308 :=
  (stitch (stitch (stitch (ofBatch line19_2272) (stitch (ofBatch line19_2275) (ofBatch line19_2278))) (stitch (ofBatch line19_2281) (stitch (ofBatch line19_2284) (ofBatch line19_2287)))) (stitch (stitch (ofBatch line19_2290) (stitch (ofBatch line19_2293) (ofBatch line19_2296))) (stitch (ofBatch line19_2299) (stitch (ofBatch line19_2302) (ofBatch line19_2305)))))

#print axioms SunPack.check19_57
end SunPack
