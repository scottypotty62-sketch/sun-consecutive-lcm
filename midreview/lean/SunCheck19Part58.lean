import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_2308 : batch plan19 2308 3 = true := by decide +kernel
private theorem line19_2311 : batch plan19 2311 3 = true := by decide +kernel
private theorem line19_2314 : batch plan19 2314 3 = true := by decide +kernel
private theorem line19_2317 : batch plan19 2317 3 = true := by decide +kernel
private theorem line19_2320 : batch plan19 2320 3 = true := by decide +kernel
private theorem line19_2323 : batch plan19 2323 3 = true := by decide +kernel
private theorem line19_2326 : batch plan19 2326 3 = true := by decide +kernel
private theorem line19_2329 : batch plan19 2329 3 = true := by decide +kernel
private theorem line19_2332 : batch plan19 2332 3 = true := by decide +kernel
private theorem line19_2335 : batch plan19 2335 3 = true := by decide +kernel
private theorem line19_2338 : batch plan19 2338 3 = true := by decide +kernel
private theorem line19_2341 : batch plan19 2341 3 = true := by decide +kernel

theorem check19_58 : RangeOK plan19 2308 2344 :=
  (stitch (stitch (stitch (ofBatch line19_2308) (stitch (ofBatch line19_2311) (ofBatch line19_2314))) (stitch (ofBatch line19_2317) (stitch (ofBatch line19_2320) (ofBatch line19_2323)))) (stitch (stitch (ofBatch line19_2326) (stitch (ofBatch line19_2329) (ofBatch line19_2332))) (stitch (ofBatch line19_2335) (stitch (ofBatch line19_2338) (ofBatch line19_2341)))))

#print axioms SunPack.check19_58
end SunPack
