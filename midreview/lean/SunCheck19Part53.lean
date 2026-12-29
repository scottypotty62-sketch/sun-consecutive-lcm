import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_2128 : batch plan19 2128 3 = true := by decide +kernel
private theorem line19_2131 : batch plan19 2131 3 = true := by decide +kernel
private theorem line19_2134 : batch plan19 2134 3 = true := by decide +kernel
private theorem line19_2137 : batch plan19 2137 3 = true := by decide +kernel
private theorem line19_2140 : batch plan19 2140 3 = true := by decide +kernel
private theorem line19_2143 : batch plan19 2143 3 = true := by decide +kernel
private theorem line19_2146 : batch plan19 2146 3 = true := by decide +kernel
private theorem line19_2149 : batch plan19 2149 3 = true := by decide +kernel
private theorem line19_2152 : batch plan19 2152 3 = true := by decide +kernel
private theorem line19_2155 : batch plan19 2155 3 = true := by decide +kernel
private theorem line19_2158 : batch plan19 2158 3 = true := by decide +kernel
private theorem line19_2161 : batch plan19 2161 3 = true := by decide +kernel

theorem check19_53 : RangeOK plan19 2128 2164 :=
  (stitch (stitch (stitch (ofBatch line19_2128) (stitch (ofBatch line19_2131) (ofBatch line19_2134))) (stitch (ofBatch line19_2137) (stitch (ofBatch line19_2140) (ofBatch line19_2143)))) (stitch (stitch (ofBatch line19_2146) (stitch (ofBatch line19_2149) (ofBatch line19_2152))) (stitch (ofBatch line19_2155) (stitch (ofBatch line19_2158) (ofBatch line19_2161)))))

#print axioms SunPack.check19_53
end SunPack
