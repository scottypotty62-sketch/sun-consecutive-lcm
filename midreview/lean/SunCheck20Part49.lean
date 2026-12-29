import SunThin20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_2160 : batch thin20 2160 4 = true := by decide +kernel
private theorem line20_2164 : batch thin20 2164 4 = true := by decide +kernel
private theorem line20_2168 : batch thin20 2168 4 = true := by decide +kernel
private theorem line20_2172 : batch thin20 2172 4 = true := by decide +kernel
private theorem line20_2176 : batch thin20 2176 4 = true := by decide +kernel
private theorem line20_2180 : batch thin20 2180 4 = true := by decide +kernel
private theorem line20_2184 : batch thin20 2184 4 = true := by decide +kernel
private theorem line20_2188 : batch thin20 2188 4 = true := by decide +kernel
private theorem line20_2192 : batch thin20 2192 4 = true := by decide +kernel
private theorem line20_2196 : batch thin20 2196 4 = true := by decide +kernel

theorem check20_49 : RangeOK thin20 2160 2200 :=
  (stitch (stitch (stitch (ofBatch line20_2160) (ofBatch line20_2164)) (stitch (ofBatch line20_2168) (stitch (ofBatch line20_2172) (ofBatch line20_2176)))) (stitch (stitch (ofBatch line20_2180) (ofBatch line20_2184)) (stitch (ofBatch line20_2188) (stitch (ofBatch line20_2192) (ofBatch line20_2196)))))

#print axioms SunPack.check20_49
end SunPack
