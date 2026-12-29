import SunThin20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_2120 : batch thin20 2120 4 = true := by decide +kernel
private theorem line20_2124 : batch thin20 2124 4 = true := by decide +kernel
private theorem line20_2128 : batch thin20 2128 4 = true := by decide +kernel
private theorem line20_2132 : batch thin20 2132 4 = true := by decide +kernel
private theorem line20_2136 : batch thin20 2136 4 = true := by decide +kernel
private theorem line20_2140 : batch thin20 2140 4 = true := by decide +kernel
private theorem line20_2144 : batch thin20 2144 4 = true := by decide +kernel
private theorem line20_2148 : batch thin20 2148 4 = true := by decide +kernel
private theorem line20_2152 : batch thin20 2152 4 = true := by decide +kernel
private theorem line20_2156 : batch thin20 2156 4 = true := by decide +kernel

theorem check20_48 : RangeOK thin20 2120 2160 :=
  (stitch (stitch (stitch (ofBatch line20_2120) (ofBatch line20_2124)) (stitch (ofBatch line20_2128) (stitch (ofBatch line20_2132) (ofBatch line20_2136)))) (stitch (stitch (ofBatch line20_2140) (ofBatch line20_2144)) (stitch (ofBatch line20_2148) (stitch (ofBatch line20_2152) (ofBatch line20_2156)))))

#print axioms SunPack.check20_48
end SunPack
