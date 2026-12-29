import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line32_2096 : batch plan32 2096 4 = true := by decide +kernel
private theorem line32_2100 : batch plan32 2100 4 = true := by decide +kernel
private theorem line32_2104 : batch plan32 2104 4 = true := by decide +kernel
private theorem line32_2108 : batch plan32 2108 4 = true := by decide +kernel
private theorem line32_2112 : batch plan32 2112 4 = true := by decide +kernel
private theorem line32_2116 : batch plan32 2116 4 = true := by decide +kernel
private theorem line32_2120 : batch plan32 2120 4 = true := by decide +kernel
private theorem line32_2124 : batch plan32 2124 4 = true := by decide +kernel
private theorem line32_2128 : batch plan32 2128 4 = true := by decide +kernel
private theorem line32_2132 : batch plan32 2132 4 = true := by decide +kernel
private theorem line32_2136 : batch plan32 2136 4 = true := by decide +kernel
private theorem line32_2140 : batch plan32 2140 4 = true := by decide +kernel

theorem check32_34 : RangeOK plan32 2096 2144 :=
  (stitch (stitch (stitch (ofBatch line32_2096) (stitch (ofBatch line32_2100) (ofBatch line32_2104))) (stitch (ofBatch line32_2108) (stitch (ofBatch line32_2112) (ofBatch line32_2116)))) (stitch (stitch (ofBatch line32_2120) (stitch (ofBatch line32_2124) (ofBatch line32_2128))) (stitch (ofBatch line32_2132) (stitch (ofBatch line32_2136) (ofBatch line32_2140)))))

#print axioms SunPack.check32_34
end SunPack
