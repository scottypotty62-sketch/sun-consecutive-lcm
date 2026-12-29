import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line32_2192 : batch plan32 2192 4 = true := by decide +kernel
private theorem line32_2196 : batch plan32 2196 4 = true := by decide +kernel
private theorem line32_2200 : batch plan32 2200 4 = true := by decide +kernel
private theorem line32_2204 : batch plan32 2204 4 = true := by decide +kernel
private theorem line32_2208 : batch plan32 2208 4 = true := by decide +kernel
private theorem line32_2212 : batch plan32 2212 4 = true := by decide +kernel
private theorem line32_2216 : batch plan32 2216 4 = true := by decide +kernel
private theorem line32_2220 : batch plan32 2220 4 = true := by decide +kernel
private theorem line32_2224 : batch plan32 2224 4 = true := by decide +kernel
private theorem line32_2228 : batch plan32 2228 4 = true := by decide +kernel
private theorem line32_2232 : batch plan32 2232 4 = true := by decide +kernel
private theorem line32_2236 : batch plan32 2236 4 = true := by decide +kernel

theorem check32_36 : RangeOK plan32 2192 2240 :=
  (stitch (stitch (stitch (ofBatch line32_2192) (stitch (ofBatch line32_2196) (ofBatch line32_2200))) (stitch (ofBatch line32_2204) (stitch (ofBatch line32_2208) (ofBatch line32_2212)))) (stitch (stitch (ofBatch line32_2216) (stitch (ofBatch line32_2220) (ofBatch line32_2224))) (stitch (ofBatch line32_2228) (stitch (ofBatch line32_2232) (ofBatch line32_2236)))))

#print axioms SunPack.check32_36
end SunPack
