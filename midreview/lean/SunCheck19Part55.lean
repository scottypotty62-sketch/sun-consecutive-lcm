import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_2200 : batch plan19 2200 3 = true := by decide +kernel
private theorem line19_2203 : batch plan19 2203 3 = true := by decide +kernel
private theorem line19_2206 : batch plan19 2206 3 = true := by decide +kernel
private theorem line19_2209 : batch plan19 2209 3 = true := by decide +kernel
private theorem line19_2212 : batch plan19 2212 3 = true := by decide +kernel
private theorem line19_2215 : batch plan19 2215 3 = true := by decide +kernel
private theorem line19_2218 : batch plan19 2218 3 = true := by decide +kernel
private theorem line19_2221 : batch plan19 2221 3 = true := by decide +kernel
private theorem line19_2224 : batch plan19 2224 3 = true := by decide +kernel
private theorem line19_2227 : batch plan19 2227 3 = true := by decide +kernel
private theorem line19_2230 : batch plan19 2230 3 = true := by decide +kernel
private theorem line19_2233 : batch plan19 2233 3 = true := by decide +kernel

theorem check19_55 : RangeOK plan19 2200 2236 :=
  (stitch (stitch (stitch (ofBatch line19_2200) (stitch (ofBatch line19_2203) (ofBatch line19_2206))) (stitch (ofBatch line19_2209) (stitch (ofBatch line19_2212) (ofBatch line19_2215)))) (stitch (stitch (ofBatch line19_2218) (stitch (ofBatch line19_2221) (ofBatch line19_2224))) (stitch (ofBatch line19_2227) (stitch (ofBatch line19_2230) (ofBatch line19_2233)))))

#print axioms SunPack.check19_55
end SunPack
