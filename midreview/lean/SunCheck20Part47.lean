import SunThin20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_2080 : batch thin20 2080 4 = true := by decide +kernel
private theorem line20_2084 : batch thin20 2084 4 = true := by decide +kernel
private theorem line20_2088 : batch thin20 2088 4 = true := by decide +kernel
private theorem line20_2092 : batch thin20 2092 4 = true := by decide +kernel
private theorem line20_2096 : batch thin20 2096 4 = true := by decide +kernel
private theorem line20_2100 : batch thin20 2100 4 = true := by decide +kernel
private theorem line20_2104 : batch thin20 2104 4 = true := by decide +kernel
private theorem line20_2108 : batch thin20 2108 4 = true := by decide +kernel
private theorem line20_2112 : batch thin20 2112 4 = true := by decide +kernel
private theorem line20_2116 : batch thin20 2116 4 = true := by decide +kernel

theorem check20_47 : RangeOK thin20 2080 2120 :=
  (stitch (stitch (stitch (ofBatch line20_2080) (ofBatch line20_2084)) (stitch (ofBatch line20_2088) (stitch (ofBatch line20_2092) (ofBatch line20_2096)))) (stitch (stitch (ofBatch line20_2100) (ofBatch line20_2104)) (stitch (ofBatch line20_2108) (stitch (ofBatch line20_2112) (ofBatch line20_2116)))))

#print axioms SunPack.check20_47
end SunPack
