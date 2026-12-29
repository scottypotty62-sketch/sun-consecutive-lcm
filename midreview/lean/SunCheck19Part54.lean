import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_2164 : batch plan19 2164 3 = true := by decide +kernel
private theorem line19_2167 : batch plan19 2167 3 = true := by decide +kernel
private theorem line19_2170 : batch plan19 2170 3 = true := by decide +kernel
private theorem line19_2173 : batch plan19 2173 3 = true := by decide +kernel
private theorem line19_2176 : batch plan19 2176 3 = true := by decide +kernel
private theorem line19_2179 : batch plan19 2179 3 = true := by decide +kernel
private theorem line19_2182 : batch plan19 2182 3 = true := by decide +kernel
private theorem line19_2185 : batch plan19 2185 3 = true := by decide +kernel
private theorem line19_2188 : batch plan19 2188 3 = true := by decide +kernel
private theorem line19_2191 : batch plan19 2191 3 = true := by decide +kernel
private theorem line19_2194 : batch plan19 2194 3 = true := by decide +kernel
private theorem line19_2197 : batch plan19 2197 3 = true := by decide +kernel

theorem check19_54 : RangeOK plan19 2164 2200 :=
  (stitch (stitch (stitch (ofBatch line19_2164) (stitch (ofBatch line19_2167) (ofBatch line19_2170))) (stitch (ofBatch line19_2173) (stitch (ofBatch line19_2176) (ofBatch line19_2179)))) (stitch (stitch (ofBatch line19_2182) (stitch (ofBatch line19_2185) (ofBatch line19_2188))) (stitch (ofBatch line19_2191) (stitch (ofBatch line19_2194) (ofBatch line19_2197)))))

#print axioms SunPack.check19_54
end SunPack
