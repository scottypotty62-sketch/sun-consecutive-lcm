import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_2236 : batch plan19 2236 3 = true := by decide +kernel
private theorem line19_2239 : batch plan19 2239 3 = true := by decide +kernel
private theorem line19_2242 : batch plan19 2242 3 = true := by decide +kernel
private theorem line19_2245 : batch plan19 2245 3 = true := by decide +kernel
private theorem line19_2248 : batch plan19 2248 3 = true := by decide +kernel
private theorem line19_2251 : batch plan19 2251 3 = true := by decide +kernel
private theorem line19_2254 : batch plan19 2254 3 = true := by decide +kernel
private theorem line19_2257 : batch plan19 2257 3 = true := by decide +kernel
private theorem line19_2260 : batch plan19 2260 3 = true := by decide +kernel
private theorem line19_2263 : batch plan19 2263 3 = true := by decide +kernel
private theorem line19_2266 : batch plan19 2266 3 = true := by decide +kernel
private theorem line19_2269 : batch plan19 2269 3 = true := by decide +kernel

theorem check19_56 : RangeOK plan19 2236 2272 :=
  (stitch (stitch (stitch (ofBatch line19_2236) (stitch (ofBatch line19_2239) (ofBatch line19_2242))) (stitch (ofBatch line19_2245) (stitch (ofBatch line19_2248) (ofBatch line19_2251)))) (stitch (stitch (ofBatch line19_2254) (stitch (ofBatch line19_2257) (ofBatch line19_2260))) (stitch (ofBatch line19_2263) (stitch (ofBatch line19_2266) (ofBatch line19_2269)))))

#print axioms SunPack.check19_56
end SunPack
