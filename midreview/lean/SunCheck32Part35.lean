import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line32_2144 : batch plan32 2144 4 = true := by decide +kernel
private theorem line32_2148 : batch plan32 2148 4 = true := by decide +kernel
private theorem line32_2152 : batch plan32 2152 4 = true := by decide +kernel
private theorem line32_2156 : batch plan32 2156 4 = true := by decide +kernel
private theorem line32_2160 : batch plan32 2160 4 = true := by decide +kernel
private theorem line32_2164 : batch plan32 2164 4 = true := by decide +kernel
private theorem line32_2168 : batch plan32 2168 4 = true := by decide +kernel
private theorem line32_2172 : batch plan32 2172 4 = true := by decide +kernel
private theorem line32_2176 : batch plan32 2176 4 = true := by decide +kernel
private theorem line32_2180 : batch plan32 2180 4 = true := by decide +kernel
private theorem line32_2184 : batch plan32 2184 4 = true := by decide +kernel
private theorem line32_2188 : batch plan32 2188 4 = true := by decide +kernel

theorem check32_35 : RangeOK plan32 2144 2192 :=
  (stitch (stitch (stitch (ofBatch line32_2144) (stitch (ofBatch line32_2148) (ofBatch line32_2152))) (stitch (ofBatch line32_2156) (stitch (ofBatch line32_2160) (ofBatch line32_2164)))) (stitch (stitch (ofBatch line32_2168) (stitch (ofBatch line32_2172) (ofBatch line32_2176))) (stitch (ofBatch line32_2180) (stitch (ofBatch line32_2184) (ofBatch line32_2188)))))

#print axioms SunPack.check32_35
end SunPack
